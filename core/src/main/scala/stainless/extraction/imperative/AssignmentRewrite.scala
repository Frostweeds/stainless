/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

/** A lambda that captures a variable the function reassigns or refreshes. */
class StaleCaptureException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this lambda captures a variable that is reassigned or refreshed in the function -- after imperative elimination the lambda would see a stale value")

/** A refresh of a variable that the function does not declare, or that is not in scope where the refresh is made. */
class UnknownVariableException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "a refresh targets a variable that is not declared in the function body -- this indicates a gap in AssignmentRewrite's analysis")

/** A refresh of a parameter that the function does not mutate, so that the change would not reach its caller. */
class UnmutatedParameterException(tree: inox.ast.Trees#Tree, parameter: String) extends AliasingRewriteException(tree,
  "this mutation also changes a parameter through an alias, but the function does not mutate that parameter, so its caller would not see the change",
  Seq(s"`$parameter` holds an object this mutation changes"))

/** A refresh under a branch condition that is out of scope. */
class ConditionOutOfScopeException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutation affects an alias only under a branch condition that is no longer in scope here " +
    "(e.g. the condition of an `if` nested in another branch), so AssignmentRewrite cannot refresh it")

/** A refresh or assertion on an index or key that is out of scope. */
class KeyOutOfScopeException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutation affects an alias stored in a collection under an index or key that is no longer in scope here, " +
    "so AssignmentRewrite cannot refresh it")

/** A mutation whose aliases cannot be refreshed definitely, for the reasons `facts` gives. */
class AmbiguousAliasException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "this mutation may or may not affect another live alias, so AssignmentRewrite cannot refresh it definitely", facts)

/** A call whose argument holds objects reachable from outside it, for the reasons `facts` gives. */
class InnerAliasException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "an object inside this call's argument is also reachable from outside the argument -- the callee may mutate or replace it, so its outside aliases cannot be refreshed definitely", facts)

trait AssignmentRewrites extends HeapApproximationAnalyses {
  import s._

  /** What the rewrite knows at an expression: the analysis of the function it is in, the variables the body declares, those of them
   * a refresh may assign (all but the parameters of its local functions), those it mentions, and the variables in scope with their
   * declarations.
   */
  private case class RewriteContext(
    analysis: HeapApproximationAnalysis,
    declared: Set[Identifier],
    refreshable: Set[Identifier],
    mentioned: Set[Identifier],
    scope: Map[Identifier, ValDef]
  ) {
    /** The context in the function whose full body is `fullBody`: its own analysis when it has one, with `params` in scope. */
    def withFunction(fullBody: Expr, params: Seq[ValDef]): RewriteContext = {
      val functionAnalysis = exprOps.deconstructSpecs(fullBody)._2
        .flatMap(body => analysis.functions.get(ExpressionID(body)))
        .fold(analysis)(_.analysis)

      copy(analysis = functionAnalysis, scope = scope ++ params.map(vd => vd.id -> vd))
    }

    /** The context where `vd` is in scope. */
    def withBinding(vd: ValDef): RewriteContext =
      copy(scope = scope + (vd.id -> vd))

    /** Whether `e` is a program point of the analysis. */
    def isAnalyzed(e: Expr): Boolean =
      analysis.graph.points.contains(ExpressionID(e))

    /** Whether `e` mentions a variable that is not in scope: one the body declares elsewhere, or one the body never mentions, such as
     * a local of a callee or one standing for the previous iterations of a loop.
     */
    def isOutOfScope(e: Expr): Boolean =
      exprOps.variablesOf(e).exists(variable => !scope.contains(variable.id) && (declared(variable.id) || !mentioned(variable.id)))
  }

  private object RewriteContext {
    /** The context at the start of `body`, analyzed by `analysis`: its parameters in scope. */
    def initial(analysis: HeapApproximationAnalysis, body: Expr): RewriteContext = {
      val refreshable = exprOps.collect[Identifier] {
        case Let(vd, _, _) => OrderedSet(vd.id)
        case LetVar(vd, _, _) => OrderedSet(vd.id)
        case Lambda(params, _) => params.map(_.id).toOrderedSet
        case _ => OrderedSet.empty
      }(body)

      val declared = refreshable ++ exprOps.collect[Identifier] {
        case LetRec(fds, _) => fds.flatMap(_.params.map(_.id)).toOrderedSet
        case _ => OrderedSet.empty
      }(body)

      val mentioned = exprOps.collect[Identifier] {
        case v: Variable => OrderedSet(v.id)
        case _ => OrderedSet.empty
      }(body)

      RewriteContext(analysis, declared, refreshable, mentioned, analysis.graph.parameters.map(vd => vd.id -> vd).toOrderedMap)
    }
  }

  /** Rewrites `body` from its heap `analysis`, in two passes. `transformAssignment` makes the refreshes of each mutation, write back
   * and call that mutates a capture follow it, only as the analysis of the function it is in finds them (see
   * `HeapApproximationAnalysis.resolveRefreshes`), and asserts before each expression the atoms that analysis recorded for it (see
   * `HeapApproximationAnalysis.obligationsAt`); an assertion that names a variable out of scope is rejected. `transformDeclaration`
   * then makes each variable assigned a `var`.
   */
  private class AssignmentRewriter(body: Expr, analysis: HeapApproximationAnalysis)(using symbols: Symbols) {
    /** `body` rewritten, after rejecting the lambdas that capture a variable it assigns or refreshes. */
    def rewrite(): Expr = {
      val assigned = transformAssignment(RewriteContext.initial(analysis, body), body)
      val promoted = exprOps.collect[Identifier] {
        case Assignment(v, _) => OrderedSet(v.id)
        case _ => OrderedSet.empty
      }(assigned)

      ensureLambdaCaptures(promoted)

      transformDeclaration(promoted, assigned)
    }

    /** Rejects a lambda, other than a postcondition, that captures a variable assigned in `body` or promoted to a `var`.
     *
     *  A promoted variable is accepted when the lambda only reads its `val` fields of immutable type: a refresh
     *  rebuilds the mutated parts of its object, so these fields have the same value in the lambda's stale copy.
     *  An assigned variable is always rejected, as it may then denote another object.
     */
    private def ensureLambdaCaptures(promoted: Set[Identifier]): Unit = {
      // Whether `lambdaBody` uses `id` only to read its `val` fields of immutable type
      def onlyReadsImmutableFields(lambdaBody: Expr, id: Identifier): Boolean = {
        def rec(e: Expr): Boolean = e match {
          case cs @ ClassSelector(v: Variable, _) if v.id == id =>
            cs.field.exists(f => !f.flags.contains(IsVar) && !symbols.isMutableType(f.tpe))
          case v: Variable => v.id != id
          case Operator(es, _) => es.forall(rec)
        }
        rec(lambdaBody)
      }

      val assigned = exprOps.collect[Identifier] {
        case Assignment(v, _) => OrderedSet(v.id)
        case _ => OrderedSet.empty
      }(body)

      val postconditions = exprOps.collect[ExpressionID] {
        case Ensuring(_, postcondition) => OrderedSet(ExpressionID(postcondition))
        case _ => OrderedSet.empty
      }(body)

      exprOps.preTraversal {
        case lambda @ Lambda(params, lambdaBody) if !postconditions(ExpressionID(lambda)) =>
          val captured = exprOps.variablesOf(lambdaBody).map(_.id) -- params.map(_.id)

          if (captured.exists(id => assigned(id) || (promoted(id) && !onlyReadsImmutableFields(lambdaBody, id)))) {
            throw StaleCaptureException(lambda)
          }

        case _ =>
      }(body)
    }

    private def transformAssignment(context: RewriteContext, e: Expr): Expr = {
      def transformChildren(e: Expr): Expr = {
        val exprOps.Deconstructor(children, builder) = e: @unchecked

        builder(children.map(transformAssignment(context, _))).copiedFrom(e)
      }

      def asserted(e: Expr, assertions: Seq[Expr], rest: Expr): Expr =
        assertions.foldRight(rest)(withAssertion(context, e, _, _))

      def useAssertions: Seq[Expr] =
        context.analysis.obligationsAt.get(ExpressionID(e)).toSeq.flatten.map { case (left, right) => Not(Equals(left, right).copiedFrom(e)).copiedFrom(e) }

      def refreshes: Seq[Expr] =
        context.analysis.graph.points.get(ExpressionID(e)).toSeq.flatMap(context.analysis.resolveRefreshes).map(refreshStatement(context, e, _))

      def refreshed: Expr =
        transformAssignment(context, Block(refreshes, UnitLiteral().copiedFrom(e)).copiedFrom(e))

      def transformApplyLetRec(call: ApplyLetRec): Expr = {
        val callRefreshes = refreshes

        if (callRefreshes.isEmpty) {
          return transformChildren(call)
        }

        val result = ValDef.fresh("result", call.getType).copiedFrom(call)

        Let(result, transformChildren(call), transformAssignment(context, Block(callRefreshes, result.toVariable).copiedFrom(call))).copiedFrom(call)
      }

      def transformAnnotated(annotated: Annotated): Expr = {
        def isMarker(flag: Flag): Boolean = ParameterWriteBack.location(flag).isDefined || flag == ParameterCopy.flag

        if (!annotated.flags.exists(isMarker)) {
          return transformChildren(annotated)
        }

        Annotated(transformAssignment(context, annotated.body), annotated.flags.filterNot(isMarker)).copiedFrom(annotated)
      }

      val transformed = e match {
        case Let(vd, value, rest) =>
          Let(vd, transformAssignment(context, value), transformAssignment(context.withBinding(vd), rest)).copiedFrom(e)

        case LetVar(vd, value, rest) =>
          LetVar(vd, transformAssignment(context, value), transformAssignment(context.withBinding(vd), rest)).copiedFrom(e)

        case Lambda(params, lambdaBody) =>
          Lambda(params, transformAssignment(context.withFunction(lambdaBody, params), lambdaBody)).copiedFrom(e)

        case LetRec(fds, rest) =>
          val transformedFds = fds.map(fd => fd.copy(fullBody = transformAssignment(context.withFunction(fd.fullBody, fd.params), fd.fullBody)))

          LetRec(transformedFds, transformAssignment(context, rest)).copiedFrom(e)

        case ParameterWriteBack(_) if context.isAnalyzed(e) => refreshed
        case _: FieldAssignment | _: ArrayUpdate | _: MutableMapUpdate if context.isAnalyzed(e) => refreshed
        case call: ApplyLetRec => transformApplyLetRec(call)
        case annotated: Annotated => transformAnnotated(annotated)
        case _ => transformChildren(e)
      }

      asserted(e, useAssertions, transformed)
    }

    private def transformDeclaration(promoted: Set[Identifier], e: Expr): Expr = {
      object transformer extends ConcreteOOSelfTreeTransformer {
        override def transform(e: Expr): Expr = e match {
          case Let(vd, value, rest) if promoted(vd.id) =>
            LetVar(transform(vd.toVar), transform(value), transform(rest)).copiedFrom(e)

          case LetVar(vd, value, rest) if promoted(vd.id) && !vd.flags.contains(IsVar) =>
            LetVar(transform(vd.toVar), transform(value), transform(rest)).copiedFrom(e)

          case v: Variable if promoted(v.id) =>
            Variable(v.id, transform(v.tpe), (v.flags :+ IsVar).distinct).copiedFrom(v)

          case _ =>
            super.transform(e)
        }
      }

      transformer.transform(e)
    }

    private def refreshStatement(context: RewriteContext, tree: Expr, refresh: Refresh): Expr = {
      if (!context.scope.contains(refresh.holder.id)) {
        throw UnknownVariableException(tree)
      }

      if (!context.refreshable(refresh.holder.id)) {
        throw UnmutatedParameterException(tree, refresh.holder.id.name)
      }

      if (context.isOutOfScope(refresh.condition)) {
        throw ConditionOutOfScopeException(tree)
      }

      if (context.isOutOfScope(refresh.value)) {
        throw KeyOutOfScopeException(tree)
      }

      val assignment = Assignment(refresh.holder, refresh.value).copiedFrom(tree)

      if (refresh.condition == BooleanLiteral(true)) {
        return assignment
      }

      val guard = Annotated(refresh.condition, Seq(DropVCs)).copiedFrom(tree)

      IfExpr(guard, assignment, UnitLiteral().copiedFrom(tree)).copiedFrom(tree)
    }

    private def withAssertion(context: RewriteContext, tree: Expr, condition: Expr, rest: Expr): Expr = {
      if (context.isOutOfScope(condition)) {
        throw KeyOutOfScopeException(tree)
      }

      Assert(condition, Some("distinct collection indices"), rest).copiedFrom(tree)
    }
  }

  /** `body`, the body of `fd`, rewritten from the heap approximation of `fd`. */
  def rewriteBody(fd: FunDef, body: Expr)(using Symbols): Expr =
    AssignmentRewriter(body, HeapApproximationAnalysis.refineDefinition(fd.typed)).rewrite()

  /** The body of the specification `lambda`, rewritten from the heap approximation of `lambda`. */
  def rewriteSpecificationBody(lambda: Lambda)(using Symbols): Expr =
    AssignmentRewriter(lambda.body, HeapApproximationAnalysis.refineSpecification(lambda)).rewrite()
}

/** Rewrites the mutations of aliased objects into assignments that refresh every variable holding them, from a heap approximation of each function. */
class AssignmentRewrite(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
  extends oo.SimplePhase
     with IdentitySorts
     with oo.SimplyCachedClasses
     with oo.SimplyCachedTypeDefs
     with AssignmentRewrites { self =>
  import s._

  override protected final val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)]((fd, context) =>
    getDependencyKey(fd.id)(using context.symbols)
  )

  /** Rewrites the functions of `symbols`, normalized first. */
  protected class TransformerContext(override val s: self.s.type, override val t: s.type)
                                    (using val symbols: s.Symbols)
    extends oo.ConcreteTreeTransformer(s, t) {

    /** The symbols with every function normalized. */
    lazy val preprocessed: s.Symbols = symbols.withFunctions(symbols.functions.values.toSeq.map(preprocessFunction))

    override def transform(fd: s.FunDef): t.FunDef = {
      given s.Symbols = preprocessed

      def rewriteSpecification(spec: exprOps.Specification): exprOps.Specification = spec match {
        case exprOps.Postcondition(lambda @ Lambda(params, post)) if exprOps.containsEffect(post) =>
          exprOps.Postcondition(Lambda(params, rewriteSpecificationBody(lambda)).copiedFrom(lambda))

        case exprOps.Precondition(pre) if exprOps.containsEffect(pre) =>
          exprOps.Precondition(rewriteSpecificationBody(Lambda(Seq.empty, pre).copiedFrom(pre)))

        case _ =>
          spec
      }

      val preprocessedFd = preprocessed.getFunction(fd.id)
      val (specs, bodyOpt) = exprOps.deconstructSpecs(preprocessedFd.fullBody)

      if (bodyOpt.isEmpty) {
        return super.transform(fd)
      }

      val body = bodyOpt.get
      val transformedBody = rewriteBody(preprocessedFd, body)
      val transformedSpecs = specs.map(rewriteSpecification)
      val transformedFullBody = exprOps.reconstructSpecs(transformedSpecs, Some(transformedBody), fd.returnType)

      super.transform(fd.copy(fullBody = transformedFullBody).copiedFrom(fd))
    }

    /** `fd` with its body and specifications preprocessed: every expression a fresh instance. */
    private def preprocessFunction(fd: FunDef): FunDef = {
      def preprocessExpression(e: Expr): Expr = exprOps.postMap {
        case v: Variable => Some(Variable(v.id, v.tpe, v.flags).copiedFrom(v))
        case e =>
          val exprOps.Deconstructor(children, builder) = e: @unchecked

          Some(builder(children).copiedFrom(e))
      }(e)

      val (specs, bodyOpt) = exprOps.deconstructSpecs(fd.fullBody)
      val preprocessedBody = bodyOpt.map(preprocessExpression)
      val preprocessedSpecs = specs.map(_.transform(preprocessExpression))

      fd.copy(fullBody = exprOps.reconstructSpecs(preprocessedSpecs, preprocessedBody, fd.returnType)).copiedFrom(fd)
    }
  }

  override protected def getContext(syms: s.Symbols) = new TransformerContext(self.s, self.t)(using syms)
}

object AssignmentRewrite {
  /** The phase over the trees `tt`. */
  def apply(tt: Trees)(using inox.Context): ExtractionPipeline {
    val s: tt.type
    val t: tt.type
  } = {
    class Impl(override val s: tt.type, override val t: tt.type) extends AssignmentRewrite(s)(t)

    new Impl(tt, tt)
  }
}
