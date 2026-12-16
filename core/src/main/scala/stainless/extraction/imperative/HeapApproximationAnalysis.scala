/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec

/** A recursive function or lambda that returns an object reachable from its parameters. */
class OpaqueEffectException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this recursive function or lambda returns an object reachable from its parameters -- " +
    "AssignmentRewrite treats its calls as opaque and cannot import such an effect")

/** A recursive function or lambda whose result or mutated parameters share a mutable object. */
class NonFreshResultException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this recursive function or lambda returns a result, or leaves a mutated parameter, in which a mutable object is shared -- " +
    "AssignmentRewrite treats its calls as opaque and assumes they leave disjoint trees")

/** A call whose effect cannot be expressed at the call site. */
class UnimportableCallException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "the effect of this call cannot be expressed at the call site")

/** A mutation or copy of an object that a loop no longer tells apart. */
class LoopSummaryException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutates or copies an object that a loop created in an earlier iteration, which the analysis no longer tells apart from the objects of other iterations")

/** A collection used together with its copy. */
class SharedCollectionException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "a collection and its copy are both used after the copy -- they share their mutable elements")

/** A mutable `Array.fill` default that is not fresh. */
class NonFreshDefaultException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "the default value of `Array.fill` must be fresh -- every position would hold the same object")

/** A call whose arguments reach a common object, for the reasons `facts` gives. */
class SharedArgumentException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "an object is reachable through two different paths of this call's arguments -- the callee assumes they are distinct", facts)

/** A call that replaces an element of a collection whose other elements are known at the call, at a position the call site cannot name. */
class ReplacedElementException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "this call replaces an element of a collection whose other elements are known here, at a position the call cannot compare with theirs", facts)

trait HeapApproximationAnalyses extends HeapApproximationGraphs {
  import s._

  /** A parameter the function mutates, and the local variable `FunctionRewrite` copied it into. */
  case class MutatedParameter(param: Identifier, copy: Identifier)

  /** Makes `holder` take `value` again after a mutation, when `condition` holds. */
  case class Refresh(holder: Variable, value: Expr, condition: Expr) {
    /** This refresh with the keys of `substitution` replaced by their values in its value and its condition. */
    def withSubstitution(substitution: Map[Expr, Expr]): Refresh =
      copy(value = exprOps.replace(substitution, value), condition = exprOps.replace(substitution, condition))
  }

  /** A variable followed by the steps of a selection such as `x.f(i)._1`. */
  private case class VariablePath(root: Variable, accessors: Seq[HeapAccessor]) {
    /** Whether `dependency` is exactly this path. */
    def isPathOf(dependency: HeapTargetDependency): Boolean =
      dependency.variable == root.id && dependency.accessors == accessors

    /** Whether `dependency` starts with this path. */
    def isPrefixOf(dependency: HeapTargetDependency): Boolean =
      dependency.variable == root.id && dependency.accessors.startsWith(accessors)
  }

  private object VariablePath {
    /** The path of the selection `e`, which must start at a variable. */
    def of(e: Expr): VariablePath = HeapAccessor.fromExpression(e) match {
      case (root: Variable, accessors) => VariablePath(root, accessors)
      case _ => throw UnrebuildableValueException(e)
    }
  }

  /** A function whose body the analysis can enter: a top-level function, a local function or a lambda. */
  sealed abstract class FunctionDefinition(using symbols: Symbols) {
    /** The free variables of the body that are not parameters, in a stable order. */
    lazy val capturedVariables: Seq[ValDef] = sorted(exprOps.variablesOf(body) -- params.map(_.toVariable))

    /** The control-flow graph of the body, over the parameters and the captured variables. */
    lazy val graph: HeapApproximationGraph = HeapApproximationGraph.build(params, capturedVariables, body)

    /** The parameters the function mutates, found from the copies that `FunctionRewrite` adds. */
    lazy val mutatedParameters: Set[MutatedParameter] = exprOps.collect[MutatedParameter] {
      case ParameterCopy(copy, parameter) if (params ++ capturedVariables).exists(param => param.id == parameter.id && symbols.isMutableType(param.tpe)) =>
        OrderedSet(MutatedParameter(parameter.id, copy.id))
      case _ =>
        OrderedSet.empty
    }(body)

    /** The parameters of the function. */
    def params: Seq[ValDef]

    /** The body of the function, without its specifications. */
    def body: Expr

    /** Whether a call to this function can reach it again. */
    def isRecursive: Boolean

    /** Whether calls to this function are summarized rather than entered. */
    def isOpaque: Boolean = isRecursive

    /** `variables` as declarations, in a stable order. */
    protected def sorted(variables: Set[Variable]): Seq[ValDef] =
      variables.toSeq.map(_.toVal).sortBy(_.id.uniqueName)
  }

  /** A top-level function. */
  case class GlobalFunctionDefinition(tfd: TypedFunDef)(using symbols: Symbols) extends FunctionDefinition {
    /** Whether the function has a body, rather than being abstract or external. */
    lazy val hasBody: Boolean = exprOps.deconstructSpecs(tfd.fullBody)._2.isDefined

    lazy val isRecursive: Boolean = symbols.isRecursive(tfd.id)

    def params: Seq[ValDef] = tfd.params
    def body: Expr = exprOps.deconstructSpecs(tfd.fullBody)._2.get
  }

  /** A function defined by a `LetRec`, with the local functions visible where it is defined. */
  case class LocalFunctionDefinition(fd: LocalFunDef, visible: Map[Identifier, LocalFunDef])(using Symbols) extends FunctionDefinition {
    /** The visible local functions that a call to this one can reach. */
    lazy val reachableCalls: Set[Identifier] = {
      @tailrec
      def reach(pending: List[Identifier], visited: Set[Identifier]): Set[Identifier] = pending match {
        case Nil => visited
        case identifier :: rest if visited(identifier) || !visible.contains(identifier) => reach(rest, visited)
        case identifier :: rest => reach(rest ++ exprOps.innerFunctionCalls(LocalFunctionDefinition.bodyOf(visible(identifier))), visited + identifier)
      }

      reach(exprOps.innerFunctionCalls(body).toList, OrderedSet.empty)
    }

    lazy val isRecursive: Boolean = reachableCalls(fd.id)

    /** The free variables of this function and of the local functions it reaches, which are all in scope where it is defined. */
    override lazy val capturedVariables: Seq[ValDef] = {
      def freeVariables(local: LocalFunDef): Set[Variable] =
        exprOps.variablesOf(LocalFunctionDefinition.bodyOf(local)) -- local.params.map(_.toVariable)

      sorted(freeVariables(fd) ++ (reachableCalls - fd.id).flatMap(id => freeVariables(visible(id))))
    }

    def params: Seq[ValDef] = fd.params
    def body: Expr = LocalFunctionDefinition.bodyOf(fd)
  }

  object LocalFunctionDefinition {
    /** The body of `local`, without its specifications. */
    def bodyOf(local: LocalFunDef): Expr = exprOps.deconstructSpecs(local.fullBody)._2.get
  }

  /** A lambda, always summarized. */
  case class LambdaFunctionDefinition(lambda: Lambda)(using Symbols) extends FunctionDefinition {
    val isRecursive: Boolean = false

    override val isOpaque: Boolean = true

    def params: Seq[ValDef] = lambda.params
    def body: Expr = lambda.body
  }

  /** The analysis of a local function or lambda body, kept to check it and to rewrite it later. */
  sealed abstract class FunctionAnalysis(using symbols: Symbols) {
    val definition: FunctionDefinition
    val analysis: HeapApproximationAnalysis

    /** The graph of the analyzed body. */
    private def graph: HeapApproximationGraph = definition.graph

    /** The captured mutable variables whose objects the body mutates, directly or by calling a local function that captures them. */
    def resolveCapturedMutations: Set[Identifier] = capturedVariablesMutatedBy(withFields = true)

    /** The captured mutable variables whose objects the body may replace an element of: those it updates at an index or key, writes
     * back into, or lets a local function it calls mutate.
     */
    def resolveCapturedReplacements: Set[Identifier] = capturedVariablesMutatedBy(withFields = false)

    private def capturedVariablesMutatedBy(withFields: Boolean): Set[Identifier] = {
      def resolveReceiver(heap: HeapPointApproximation, receiver: Expr): HeapTargetSet =
        heap.dereference(heap.references(analysis.resolveLocation(heap, receiver))).toTargets

      def resolveCalleeCaptures(heap: HeapPointApproximation, id: Identifier): HeapTargetSet = {
        val callee = analysis.resolveLocalFunction(id).filterNot(_.isRecursive)
        val captures = callee.toSeq.flatMap(_.capturedVariables).filter(vd => symbols.isMutableType(vd.tpe))

        HeapTargetSet.from(captures.flatMap(vd => heap.resolveObjectGraph(HeapVariable(vd.id)).targets.targets))
      }

      def resolveMutated(heap: HeapPointApproximation, e: Expr): HeapTargetSet = e match {
        case FieldAssignment(receiver, _, _) if withFields => resolveReceiver(heap, receiver)
        case ArrayUpdate(receiver, _, _) => resolveReceiver(heap, receiver)
        case MutableMapUpdate(receiver, _, _) => resolveReceiver(heap, receiver)
        case assignment @ ParameterWriteBack(_) => heap.resolveObjectGraph(HeapVariable(assignment.v.id)).targets
        case ApplyLetRec(id, _, _, _, _) => resolveCalleeCaptures(heap, id)
        case _ => HeapTargetSet(OrderedSet.empty)
      }

      def isMutated(variable: HeapVariable): Boolean = graph.points.values.exists { point =>
        analysis.heapAt.get(point.id).exists { heap =>
          val mutated = resolveMutated(heap, point.e)

          val graph = heap.resolveObjectGraph(variable)

          !graph.targets.intersect(mutated).isEmpty || (!mutated.isEmpty && graph.isOpaque)
        }
      }

      definition.capturedVariables
        .filter(vd => symbols.isMutableType(vd.tpe))
        .map(vd => HeapVariable(vd.id))
        .filter(isMutated)
        .map(_.identifier)
        .toOrderedSet
    }

    /** Rejects a body that mutates an object reachable from a captured mutable variable. */
    def ensureNoCapturedMutation(): Unit = {
      if (resolveCapturedMutations.nonEmpty) {
        throw CapturedMutationException(definition.body)
      }
    }
  }

  /** The analysis of a local function. */
  case class LocalFunctionAnalysis(definition: LocalFunctionDefinition, analysis: HeapApproximationAnalysis)(using Symbols) extends FunctionAnalysis

  /** The analysis of a lambda. */
  case class LambdaFunctionAnalysis(definition: LambdaFunctionDefinition, analysis: HeapApproximationAnalysis)(using Symbols) extends FunctionAnalysis

  /** The heap at every program point of a function graph, the atoms asserted before each expression whose refreshes or the
   * disjointness of whose arguments depend on them, and the functions analyzed so far, those of the enclosing functions included.
   */
  case class HeapApproximationAnalysis(
    graph: HeapApproximationGraph,

    heapAt: Map[ExpressionID, HeapPointApproximation],
    obligationsAt: Map[ExpressionID, Set[(Expr, Expr)]] = OrderedMap.empty,

    definitions: Map[Identifier, FunctionDefinition] = OrderedMap.empty,
    functions: Map[ExpressionID, FunctionAnalysis] = OrderedMap.empty
  ) {
    /** The heap leaving `point`, without the results it read, empty when the point has not been reached yet. */
    private def resolveHeapAt(point: ExpressionID): HeapPointApproximation =
      heapAt
        .get(point)
        .fold(HeapPointApproximation.empty(graph.pointAt(point)))(_.withoutResults(graph.dependsOn(point)))

    /** The heap flowing into `point` from its single parent, pruned to the scope of the point. */
    private def resolveParentHeap(point: ProgramPoint)(using Symbols): HeapPointApproximation = {
      val parents = graph.parentsOf(point)

      if (parents.size > 1) {
        throw new IllegalStateException(s"${point.e} has several parents but is not a join point")
      }

      parents.headOption
        .fold(HeapPointApproximation.empty(point.scope))(parent => resolveHeapAt(parent.id))
        .finalize(point.scope)
    }

    /** Records `heap` at `point`, after forgetting the variables of the graph that are dead there.
     *
     * Forgetting a dead variable is only an optimization, unlike the pruning of what goes out of scope. It keeps the unmutated
     * parameters, whose trees the exit of an opaque function is checked against, the variables `point` writes, whose new value its
     * heap must still show, and those reaching a collection that a pending result reaches, or a collection that none of the kept
     * variables and pending results reaches but one of whose elements holds what they reach, as the refreshes of that element go
     * through it. Both are judged where every guard holds its `thenn`, as the refreshes are (see `resolveRefreshes`).
     */
    private def withHeap(point: ProgramPoint, heap: HeapPointApproximation)(using Symbols): HeapApproximationAnalysis = {
      val unused = heap.variables.collect {
        case HeapVariable(identifier) if graph.locals(identifier) && !graph.unmutatedParameters(identifier) && !graph.variablesLiveAt(point)(identifier) && !point.assignedVariables(identifier) => identifier
      }

      val refreshed = heap.withDistinctIndices
      val pending = refreshed.results.values.flatMap(refreshed.resolveObjectGraph(_).targets.values).filter(value => refreshed.contains(value.elements)).toOrderedSet

      @tailrec
      def resolveDead(dead: Set[Identifier]): Set[Identifier] = {
        val held = (refreshed.variables.map(_.identifier) -- dead).flatMap(identifier => refreshed.resolveVariable(identifier).toSet) ++ refreshed.results.values
        val reached: Set[HeapValue] = held.flatMap(refreshed.resolveObjectGraph(_).targets.values)

        def holdsReached(collection: HeapValue): Boolean =
          refreshed.resolveElements(collection).exists(element => refreshed.resolveObjectGraph(element).targets.values.exists(reached))

        val needed = dead.filter { identifier =>
          refreshed.resolveObjectGraph(HeapVariable(identifier)).targets.values.exists(value => pending(value) || (!reached(value) && holdsReached(value)))
        }

        if (needed.isEmpty) {
          return dead
        }

        resolveDead(dead -- needed)
      }

      val dead = resolveDead(unused)
      val pruned = heap
        .withoutReferencesOf(dead)
        .finalize(heap.scope)

      copy(heapAt = heapAt + (point.id -> pruned))
    }

    /** The local function named `id`, if it is known. */
    def resolveLocalFunction(id: Identifier): Option[LocalFunctionDefinition] =
      definitions.get(id).collect { case definition: LocalFunctionDefinition => definition }

    private def resolveCapturedMutations(call: Expr): Set[Identifier] = call match {
      case ApplyLetRec(id, _, _, _, _) =>
        resolveLocalFunction(id)
          .flatMap(definition => functions.get(ExpressionID(definition.body)))
          .fold(OrderedSet.empty[Identifier])(_.resolveCapturedMutations)
      case _ =>
        OrderedSet.empty
    }

    /** Whether `call` is entered rather than summarized: its body is known and it is not recursive. */
    private def isEntered(call: Expr)(using symbols: Symbols): Boolean = call match {
      case fi: FunctionInvocation => exprOps.deconstructSpecs(fi.tfd.fullBody)._2.isDefined && !symbols.isRecursive(fi.id)
      case ApplyLetRec(id, _, _, _, _) => resolveLocalFunction(id).exists(!_.isRecursive)
      case _ => false
    }

    /** The object `e` designates in `heap`, looking through bindings to the expression producing the value. */
    def resolveLocation(heap: HeapPointApproximation, e: Expr): HeapLocation =
      heap.results(graph.exitOf(e))

    /** The reference to the result of `e`, or none when `e` is not mutable. */
    private def resolveExpression(heap: HeapPointApproximation, e: Expr)(using symbols: Symbols): HeapReference = {
      if (!symbols.isMutableType(e.getType)) {
        return NoHeapReference
      }

      ExactHeapReference(resolveLocation(heap, e))
    }

    /** The refreshes that make the variables holding what the expression of `point` changes follow it in the rewritten program,
     * computed on the heap leaving it where every guard holds its `thenn` and each condition or guard on a variable out of scope there,
     * which the program cannot test, holds both its sides: the atoms on which they depend are asserted before it (see `obligationsAt`).
     *
     * A field, element or key assignment refreshes its receiver and the variables sharing what it mutates, a write back the path it
     * writes, and a call to a local function the captured variables that the analysis of that function, known here, finds it mutates,
     * each with the variables holding what is inside them. A call this analysis does not know to mutate a capture refreshes nothing.
     */
    def resolveRefreshes(point: ProgramPoint)(using Symbols): Seq[Refresh] =
      resolveEffect(point, resolveCapturedMutations(point.e), OrderedMap.empty)._1

    /** The atoms the program asserts before the expression of `point`, which `heapAt` holds the heap leaving: those of the guards of
     * that heap, and of the heap flowing into a call, on which what it refreshes or the disjointness of its arguments depends (see
     * `resolveRefreshes`). An atom `k != m` is asserted when the refreshes, or the pending results holding what it mutates, differ
     * between the heap where every guard holds its `thenn` and the heap where `k == m`, with its elements at `k` and `m` made one and
     * every other guard holding its `thenn`; the refreshes of the first are compared as if `k == m` too, and in both the conditions of
     * the refreshes of a variable to a same value are joined and simplified. An atom whose case cannot be refreshed is asserted. So is
     * an atom whose case makes the arguments, or captured variables, of a call share an object, as they do not where every guard holds
     * its `thenn` (see `ensureDistinctArguments`). Both, like the refreshes, read each condition and guard on a
     * variable out of scope at `point` as both its sides, as the program cannot test it there.
     */
    private def resolveUseObligations(point: ProgramPoint)(using Symbols): Set[(Expr, Expr)] = {
      val captured = resolveCapturedMutations(point.e)

      val (args, capturedObjects) = resolveDistinctArguments(point)
      val parent = Option.when(args.nonEmpty || capturedObjects.nonEmpty)(resolveNamed(point, resolveParentHeap(point)))

      val (refreshes, pending) = try {
        resolveEffect(point, captured, OrderedMap.empty)
      } catch {
        case _: AliasingRewriteException | _: HeapError => (Seq.empty, OrderedSet.empty[ExpressionID])
      }

      val hasEffect = refreshes.nonEmpty || pending.nonEmpty

      if (!hasEffect && parent.isEmpty) {
        return OrderedSet.empty
      }

      def isEffectDistinguishing(atom: (Expr, Expr)): Boolean = {
        if (!hasEffect) {
          return false
        }

        val equal = resolveEquality(atom)
        val substituted = refreshes.map(_.withSubstitution(equal))

        try {
          val (equalRefreshes, equalPending) = resolveEffect(point, captured, equal)

          normalized(equalRefreshes) != normalized(substituted) || equalPending != pending
        } catch {
          case _: AliasingRewriteException | _: HeapError => true
        }
      }

      def isSharingDistinguishing(atom: (Expr, Expr)): Boolean =
        parent.exists(heap => resolveSharedArguments(resolveCase(heap, resolveEquality(atom)), args, capturedObjects).isDefined)

      def isDistinguishing(atom: (Expr, Expr)): Boolean =
        isEffectDistinguishing(atom) || isSharingDistinguishing(atom)

      val heaps = heapAt.get(point.id).map(resolveNamed(point, _)).toSeq ++ parent

      heaps.flatMap(_.atoms).toOrderedSet.filter(isDistinguishing)
    }

    private def normalized(refreshes: Seq[Refresh]): Seq[((Variable, Expr), Set[Set[Expr]])] = {
      def conjunctions(condition: Expr): Set[Set[Expr]] = condition match {
        case Or(disjuncts) => disjuncts.flatMap(conjunctions).toOrderedSet
        case And(conjuncts) => OrderedSet(conjuncts.toOrderedSet)
        case BooleanLiteral(true) => OrderedSet(OrderedSet.empty[Expr])
        case literal => OrderedSet(OrderedSet(literal))
      }

      def negation(literal: Expr): Expr = literal match {
        case Not(inner) => inner
        case _ => Not(literal)
      }

      @tailrec
      def simplified(disjunction: Set[Set[Expr]]): Set[Set[Expr]] = {
        val absorbed = disjunction.filterNot(conjunction => disjunction.exists(other => other != conjunction && other.subsetOf(conjunction)))
        val resolved = absorbed.toSeq.combinations(2).collectFirst {
          case Seq(first, second) if first.size == second.size && first.exists(literal => second(negation(literal)) && first - literal == second - negation(literal)) =>
            val literal = first.find(literal => second(negation(literal))).get

            absorbed - first - second + (first - literal)
        }

        if (resolved.isEmpty) {
          return absorbed
        }

        simplified(resolved.get)
      }

      refreshes
        .orderedGroupMapReduce(refresh => (refresh.holder, refresh.value))(refresh => conjunctions(refresh.condition))(_ ++ _)
        .toSeq
        .map { case (assignment, disjunction) => assignment -> simplified(disjunction) }
    }

    private def resolveEquality(atom: (Expr, Expr)): Map[Expr, Expr] = atom match {
      case (first, second) if !exprOps.exists(_ == second)(first) => OrderedMap(second -> first)
      case (first, second) => OrderedMap(first -> second)
    }

    private def resolveNamed(point: ProgramPoint, heap: HeapPointApproximation): HeapPointApproximation = {
      val outOfScope = graph.locals -- graph.variablesInScopeAt(point)

      heap.withoutConditionOn(outOfScope).withoutGuardOn(outOfScope)
    }

    private def resolveCase(heap: HeapPointApproximation, equal: Map[Expr, Expr]): HeapPointApproximation = {
      if (equal.isEmpty) {
        return heap.withDistinctIndices
      }

      heap.withSubstitution(equal).withDistinctIndices
    }

    private def resolveEffect(point: ProgramPoint, captured: Set[Identifier], equal: Map[Expr, Expr])(using symbols: Symbols): (Seq[Refresh], Set[ExpressionID]) = {
      val tree = point.e

      if (!heapAt.contains(point.id)) {
        return (Seq.empty, OrderedSet.empty)
      }

      lazy val heap = resolveCase(resolveNamed(point, heapAt(point.id)), equal)

      def substituted(e: Expr): Expr = if (equal.isEmpty) e else exprOps.replace(equal, e)

      def resolveCallHeap(call: ProgramPoint): Option[HeapPointApproximation] =
        Option.when(isEntered(call.e))(resolveCase(resolveNamed(point, resolveParentHeap(call)), equal))

      def mutation(receiver: Expr, accessor: HeapAccessor, value: Expr): (Seq[Refresh], Set[HeapValue]) = {
        val location = resolveLocation(heap, receiver)

        (mutationRefreshes(tree, heap, location, substituted(receiver), accessor, substituted(value)), heap.resolveValues(location))
      }

      val (refreshes, mutated) = tree match {
        case FieldAssignment(receiver, selector, value) => mutation(receiver, FieldAccessor(selector), value)
        case ArrayUpdate(receiver, index, value) => mutation(receiver, ElementAccessor(substituted(index)), value)
        case MutableMapUpdate(receiver, key, value) => mutation(receiver, ElementAccessor(substituted(key)), value)

        case writeBack @ ParameterWriteBack(target) =>
          val path = VariablePath.of(substituted(target))
          val before = exprOps.variablesOf(writeBack.value).toSeq.flatMap(variable => graph.resultCalls.get(variable.id)).headOption.flatMap(resolveCallHeap)
          val written = heap.resolveObjectGraph(HeapVariable(path.root.id)).resolvePath(path.accessors).values

          (writeBackRefreshes(writeBack, heap, before, path, substituted(writeBack.value)), written)

        case call: ApplyLetRec if captured.nonEmpty =>
          val captures = resolveLocalFunction(call.id).toSeq.flatMap(_.capturedVariables).filter(vd => captured(vd.id))
          val before = resolveCallHeap(point)
          val reached = captures.flatMap(vd => heap.resolveObjectGraph(HeapVariable(vd.id)).targets.values).toOrderedSet

          (captures.flatMap(vd => pathRefreshes(tree, heap, before, VariablePath(vd.toVariable, Seq.empty), OrderedSet.empty)), reached)

        case _ =>
          return (Seq.empty, OrderedSet.empty)
      }

      val pending = heap.results.toSeq.collect {
        case (site, location) if site != point.id && !graph.dependsOn(point.id)(site) && heap.resolveObjectGraph(location).targets.values.exists(mutated) => site
      }

      (refreshes, pending.toOrderedSet)
    }

    private def resolveGlobalDefinition(e: FunctionInvocation)(using Symbols): GlobalFunctionDefinition =
      definitions
        .get(e.id)
        .collect { case definition: GlobalFunctionDefinition if definition.tfd == e.tfd => definition }
        .getOrElse(GlobalFunctionDefinition(e.tfd))

    private def resolveDistinctArguments(point: ProgramPoint)(using symbols: Symbols): (Seq[Expr], Seq[HeapObject]) = point.e match {
      case e: FunctionInvocation =>
        val definition = resolveGlobalDefinition(e)

        (if (!definition.hasBody || definition.mutatedParameters.nonEmpty) e.args else Seq.empty, Seq.empty)

      case e: ApplyLetRec =>
        val captured = resolveLocalFunction(e.id).toSeq
          .flatMap(_.capturedVariables)
          .filter(vd => symbols.isMutableType(vd.tpe))
          .map(vd => HeapVariable(vd.id))

        (e.args, captured)

      case e: Application =>
        (e.args, Seq.empty)

      case _ =>
        (Seq.empty, Seq.empty)
    }

    private def resolveSharedArguments(heap: HeapPointApproximation, args: Seq[Expr], captured: Seq[HeapObject])(using symbols: Symbols): Option[Seq[String]] = {
      val mutableArgs = args.filter(arg => symbols.isMutableType(arg.getType))
      val sources = mutableArgs.map(arg => resolveLocation(heap, arg)) ++ captured
      val labels = mutableArgs.map(arg => s"`${arg.asShortString(40)}`") ++ captured.map(_.asString)

      val graphs = labels.zip(sources.map(heap.resolveObjectGraph))
      val overlapping = graphs
        .combinations(2)
        .map { case Seq((firstLabel, first), (secondLabel, second)) => (firstLabel, secondLabel, first.targets.intersect(second.targets)) }
        .collectFirst { case (firstLabel, secondLabel, common) if !common.isEmpty =>
          Seq(s"$firstLabel and $secondLabel both reach ${common.values.map(_.asString).toSeq.sorted.head}")
        }

      val entangled = graphs.collectFirst { case (label, graph) if !graph.isTree =>
        val facts = try {
          graph.ensureIsTree()
          Seq.empty
        } catch {
          case error: HeapError => error.facts
        }

        s"what $label reaches is not a tree" +: facts
      }

      overlapping.orElse(entangled)
    }

    private def resolveVariable(tree: Expr, identifier: Identifier): Variable =
      graph.declarations.get(identifier)
        .map(_.toVariable)
        .getOrElse(throw UnknownVariableException(tree))

    private def pathRefresh(tree: Expr, identifier: Identifier, accessors: Seq[HeapAccessor], value: Expr, condition: Set[HeapTargetCondition])(using Symbols): Refresh = {
      val holder = resolveVariable(tree, identifier)

      Refresh(holder, HeapAccessor.updated(holder, accessors, value), HeapTargetCondition.toExpression(condition, tree))
    }

    private def elementRefreshes(tree: Expr, heap: HeapPointApproximation, dependencyGraph: HeapObjectDependencyGraph, targets: HeapTargetSet)(using Symbols): Seq[Refresh] = {
      def firstHeld(dependency: HeapTargetDependency): HeapObject =
        dependency.slots.headOption.fold(dependency.target)(_.owner)

      val mutated = targets.values
      val traversed = mutated ++ dependencyGraph.dependenciesOn(targets).flatMap(_.values)
      val collections: Set[HeapValue] = (traversed -- mutated).filter(value => heap.contains(value.elements))
      val reachable = HeapTargetSet.from(collections.flatMap(heap.resolveObjectGraph(_).targets.targets))
      val bound = reachable.filter(target => !traversed(target.value))

      bound.targets.toSeq.flatMap { target =>
        val dependencies = heap.resolveDependencyGraph(heap.resolveObjectGraph(target.value)).dependenciesOn(HeapTargetSet(OrderedSet(target)))
          .filterNot(dependency => graph.writtenBackResults(dependency.variable))
        val source = dependencies.find(_.values.exists(collections))
        val sourceConditions = source.toSeq
          .flatMap(sourcePath => dependencies.filter(dependency => dependency.variable == sourcePath.variable && dependency.slots == sourcePath.slots))
          .map(_.condition)
          .toOrderedSet
        val aliases = dependencies.filterNot { dependency =>
          source.exists(sourcePath => (sourcePath.variable == dependency.variable && sourcePath.slots == dependency.slots) || (sourcePath.accessors == dependency.accessors && firstHeld(sourcePath) == firstHeld(dependency)))
        }

        if (aliases.nonEmpty && source.isEmpty) {
          throw AmbiguousAliasException(tree, Seq(
            s"${aliases.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} hold ${target.value.asString}, an element of ${collections.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
            "no path through that collection reaches it"
          ))
        }

        aliases.foreach(dependencyGraph.ensureNotAmbiguous)

        val conditionsByPath = aliases.orderedGroupMapReduce(dependency => (dependency.variable, dependency.accessors))(dependency => HeapTargetCondition.and(OrderedSet(dependency.condition), sourceConditions))(_ ++ _)

        conditionsByPath.toSeq.map { case ((identifier, accessors), conditions) =>
          val value = HeapAccessor.toExpression(resolveVariable(tree, source.get.variable), source.get.accessors)

          pathRefresh(tree, identifier, accessors, value, conditions)
        }
      }
    }

    private def aliasRefreshes(tree: Expr, heap: HeapPointApproximation, dependencyGraph: HeapObjectDependencyGraph, receiver: Expr, ownPath: VariablePath, sharing: Seq[HeapTargetDependency], targets: HeapTargetSet, excluded: Set[Identifier])(using Symbols): Seq[Refresh] = {
      def isCyclic(accessors: Seq[HeapAccessor]): Boolean = targets.targets.exists { target =>
        accessors.exists(_.isInstanceOf[ElementAccessor]) || heap.resolveObjectGraph(target.value).resolvePath(accessors).values.contains(target.value)
      }

      def isInfeasible(dependency: HeapTargetDependency): Boolean = {
        val (shorter, longer) = if (dependency.accessors.size < ownPath.accessors.size) (dependency.accessors, ownPath.accessors) else (ownPath.accessors, dependency.accessors)

        dependency.variable == ownPath.root.id && shorter.size < longer.size && longer.startsWith(shorter) && !isCyclic(longer.drop(shorter.size))
      }

      def isShared(dependency: HeapTargetDependency): Boolean = sharing.exists { shared =>
        shared.variable == dependency.variable && shared.accessors == dependency.accessors && dependency.condition.implies(shared.condition)
      }

      val aliases = dependencyGraph.dependenciesOn(targets)
        .filterNot(ownPath.isPathOf)
        .filterNot(dependency => excluded(dependency.variable))
        .filterNot(isInfeasible)
        .filterNot(isShared)

      if (aliases.nonEmpty && !targets.isDisjoint) {
        throw AmbiguousAliasException(tree, Seq(
          s"`${receiver.asShortString(40)}` may denote ${targets.values.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
          s"${aliases.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} may hold the one mutated"
        ))
      }

      aliases.foreach(dependencyGraph.ensureNotAmbiguous)

      val conditionsByPath = aliases.orderedGroupMapReduce(dependency => (dependency.variable, dependency.accessors))(dependency => OrderedSet(dependency.condition))(_ ++ _)

      conditionsByPath.toSeq.map { case ((identifier, accessors), conditions) =>
        pathRefresh(tree, identifier, accessors, receiver, conditions)
      }
    }

    private def mutationRefreshes(tree: Expr, heap: HeapPointApproximation, location: HeapLocation, receiver: Expr, accessor: HeapAccessor, value: Expr)(using Symbols): Seq[Refresh] = try {
      val targets = heap.dereference(heap.references(location)).toTargets
      val path = VariablePath.of(receiver)
      val dependencyGraph = heap.resolveDependencyGraph(heap.resolveObjectGraph(location))
      val dependencies = dependencyGraph.dependencies
      val ownLocations = dependencies.filter(dependency => dependency.target.isLocation && path.isPathOf(dependency))
      val sharing = for {
        dependency <- dependencies.toSeq
        if dependency.target.isLocation && dependency.variable != path.root.id
        own <- ownLocations
        if own.target == dependency.target && !own.condition.isDisjoint(dependency.condition)
      } yield dependency.copy(condition = dependency.condition.and(own.condition))
      val ownRefresh = Refresh(path.root, HeapAccessor.updated(path.root, path.accessors :+ accessor, value), BooleanLiteral(true).copiedFrom(tree))
      val sharedRefreshes = sharing
        .orderedGroupMapReduce(shared => (shared.variable, shared.accessors))(shared => OrderedSet(shared.condition))(_ ++ _)
        .toSeq
        .sortBy { case ((identifier, accessors), _) => (identifier.uniqueName, accessors.toString) }
        .map { case ((identifier, accessors), conditions) => pathRefresh(tree, identifier, accessors, receiver, conditions) }

      ownRefresh +: (aliasRefreshes(tree, heap, dependencyGraph, receiver, path, sharing, targets, OrderedSet.empty) ++ sharedRefreshes ++ elementRefreshes(tree, heap, dependencyGraph, targets))
    } catch {
      case error: HeapError => throw AmbiguousAliasException(tree, error.facts)
    }

    private def innerRefreshes(tree: Expr, heap: HeapPointApproximation, before: Option[HeapPointApproximation], path: VariablePath, excluded: Set[Identifier])(using Symbols): Seq[Refresh] = try {
      def isUnchanged(previous: HeapPointApproximation, held: HeapObject): Boolean = {
        val reached = previous.resolveObjectGraph(held).targets.values ++ heap.resolveObjectGraph(held).targets.values

        reached.forall { target =>
          val slots = previous.resolveSlots(target) ++ heap.resolveSlots(target)
          val holders = if (previous.contains(target)) slots :+ target else slots

          holders.forall(holder => previous.references.get(holder) == heap.references.get(holder))
        }
      }

      val holderHeap = before.getOrElse(heap)
      val objectGraph = holderHeap.resolveObjectGraph(HeapVariable(path.root.id))
      val dependencyGraph = holderHeap.resolveDependencyGraph(objectGraph)
      val roots = objectGraph.resolvePath(path.accessors)
      val inner = roots.flatMap(holderHeap.resolveObjectGraph(_).targets).filter(reached => !roots.values(reached.value))
      val rootDependencies = dependencyGraph.dependenciesOn(roots)
      val holders = dependencyGraph.dependenciesOn(inner)
        .filterNot(path.isPrefixOf)
        .filterNot(dependency => excluded(dependency.variable))
        .filterNot(dependency => rootDependencies.exists(_.isPrefixOf(dependency)))

      if (holders.isEmpty) {
        return Seq.empty
      }

      val argument = HeapAccessor.asString(path.root.id, path.accessors)
      val previous = before.getOrElse(throw InnerAliasException(tree, Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} also reach objects inside $argument")))

      holders.foreach(dependencyGraph.ensureNotAmbiguous)

      val conditionsByHolder = holders.orderedGroupMapReduce(holder => (holder.variable, holder.accessors, holder.target))(holder => OrderedSet(holder.condition))(_ ++ _)

      conditionsByHolder.toSeq.flatMap { case ((variable, accessors, held), conditions) =>
        val holderPath = HeapAccessor.asString(variable, accessors)
        val sources = heap.resolveDependencyGraph(heap.resolveObjectGraph(held)).dependencies

        sources.find(source => source.target == held && path.isPrefixOf(source)) match {
          case Some(source) =>
            Seq(pathRefresh(tree, variable, accessors, HeapAccessor.toExpression(path.root, source.accessors), conditions))

          case None if isUnchanged(previous, held) =>
            Seq.empty

          case None =>
            throw InnerAliasException(tree, Seq(
              s"$holderPath holds ${held.asString}, which is inside $argument",
              "the call may replace it there"
            ))
        }
      }
    } catch {
      case error: HeapError => throw InnerAliasException(tree, error.facts)
    }

    private def pathRefreshes(tree: Expr, heap: HeapPointApproximation, before: Option[HeapPointApproximation], path: VariablePath, excluded: Set[Identifier])(using Symbols): Seq[Refresh] = try {
      val objectGraph = heap.resolveObjectGraph(HeapVariable(path.root.id))
      val targets = objectGraph.resolvePath(path.accessors)
      val receiver = HeapAccessor.toExpression(path.root, path.accessors)
      val dependencyGraph = heap.resolveDependencyGraph(objectGraph)

      (aliasRefreshes(tree, heap, dependencyGraph, receiver, path, Seq.empty, targets, excluded) ++ elementRefreshes(tree, heap, dependencyGraph, targets)).filterNot(refresh => excluded(refresh.holder.id)) ++
        innerRefreshes(tree, heap, before, path, excluded)
    } catch {
      case error: HeapError => throw AmbiguousAliasException(tree, error.facts)
    }

    private def writeBackRefreshes(tree: Assignment, heap: HeapPointApproximation, before: Option[HeapPointApproximation], path: VariablePath, value: Expr)(using Symbols): Seq[Refresh] = {
      val valueVariables = exprOps.variablesOf(value).map(_.id)
      val ownRefresh = Refresh(tree.v, value, BooleanLiteral(true).copiedFrom(tree))

      ownRefresh +: pathRefreshes(tree, heap, before, path, valueVariables)
    }

    /** Records the definition of the function `identifier`. */
    private def withDefinition(identifier: Identifier, definition: FunctionDefinition): HeapApproximationAnalysis =
      copy(definitions = definitions + (identifier -> definition))

    /** Records the analysis of the function whose body is `body`. */
    private def withFunction(body: ExpressionID, function: FunctionAnalysis): HeapApproximationAnalysis =
      copy(functions = functions + (body -> function))

    /** Rejects an opaque function whose result or mutated parameters a caller could not rebuild from its summary: they must end as disjoint trees, apart from what its other parameters reach. */
    private def ensureOpaque(definition: FunctionDefinition)(using Symbols): Unit = {
      def isCopy(e: Expr): Boolean = e match {
        case Variable(id, _, _) => definition.mutatedParameters.exists(_.copy == id)
        case _ => false
      }

      def resolveReturned(exit: HeapPointApproximation): Set[HeapValue] = {
        def resultsOf(e: Expr): Seq[Expr] = e match {
          case Let(_, _, rest) => resultsOf(rest)
          case LetVar(_, _, rest) => resultsOf(rest)
          case Block(_, last) => resultsOf(last)
          case other => Seq(other)
        }

        val returns = exprOps.collect[Expr] {
          case Return(e) => OrderedSet(e)
          case _ => OrderedSet.empty
        }(definition.body)

        val returnedIDs = (resultsOf(definition.body) ++ returns)
          .map(ExpressionID(_))
          .toOrderedSet

        exit
          .dereference(exit.resolveResult(graph.exitpoint))
          .flatMap {
            case tuple: HeapTuple if returnedIDs(ExpressionID(tuple.site.expr)) =>
              val Tuple(exprs) = tuple.site.expr: @unchecked
              val components = exprs.zipWithIndex.collect {
                case (component, index) if !isCopy(component) => exit.dereference(exit.references(HeapTupleField(tuple, TupleAccessor(index + 1))))
              }

              HeapReference.union(components)

            case target =>
              ExactHeapReference(target)
          }
          .toSet
          .collect { case value: HeapValue => value }
      }

      def returnsParameter(exit: HeapPointApproximation): Boolean = {
        val returned = resolveReturned(exit).flatMap(value => exit.resolveObjectGraph(value).targets.values)
        val reachable = graph.unmutatedParameters.flatMap(id => exit.resolveObjectGraph(HeapVariable(id)).targets.values)

        reachable.exists(returned)
      }

      def leavesEntangled(exit: HeapPointApproximation): Boolean =
        exit.results
          .get(graph.exitpoint)
          .map(exit.resolveObjectGraph)
          .exists(graph => graph.isShared || !graph.isTree)

      val exit = resolveHeapAt(graph.exitpoint)

      if (returnsParameter(exit)) {
        throw OpaqueEffectException(definition.body)
      }

      if (leavesEntangled(exit)) {
        throw NonFreshResultException(definition.body)
      }
    }
  }

  /** Refines the heap of each program point from its parents, one expression at a time.
   *
   * The diagrams on the refiners use this notation:
   * {{{
   *   x --> o          the variable x points to o
   *   @e               the location holding the result of e
   *   e'               e, one loop iteration back
   *   #e               the opaque location of what e created in earlier loop iterations, or of the originals first seen at e
   *   o.f, o[i]        a slot of o: a field, a tuple component or an element
   *   o*               the elements of the collection o, shared by the collections pointing to it
   *   original(o.f)    what o.f held before anything assigned it
   *   @original(o.f)   the location where o.f holds original(o.f)
   *   a | b            either a or b
   *   c ? a : b        a when c holds, b otherwise
   *   {k != m ? a : b} a when the indices k and m differ, b otherwise: the program asserts k != m before relying on which
   * }}}
   */
  object HeapApproximationAnalysis {
    /** Analyzes a top-level function. */
    def refineDefinition(tfd: TypedFunDef)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = GlobalFunctionDefinition(tfd)

      refineFunction(HeapApproximationAnalysis(definition.graph, OrderedMap.empty), definition)
    }

    /** Analyzes a specification, such as a postcondition, as a lambda over the variables it reads. */
    def refineSpecification(lambda: Lambda)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = LambdaFunctionDefinition(lambda)

      refineFunction(HeapApproximationAnalysis(definition.graph, OrderedMap.empty), definition)
    }

    /** Analyzes the body of `definition` from its parameters, knowing the functions of `enclosing` and their analyses: a call in the
     * body to one of them is entered or summarized as from the body of `enclosing`.
     */
    private def refineFunction(enclosing: HeapApproximationAnalysis, definition: FunctionDefinition)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = definition.graph
      val entryHeap = HeapPointApproximation.initial(graph.pointAt(graph.entrypoint), graph.parameters)
      val analysis = refineBody(enclosing.copy(graph = graph, heapAt = OrderedMap(graph.entrypoint -> entryHeap), obligationsAt = OrderedMap.empty), isDischarging = true)

      if (definition.isOpaque) {
        analysis.ensureOpaque(definition)
      }

      analysis
    }

    /** Refines the points of the graph until no heap changes.
     *
     * A point is refined after the points leading to it: a loop-free body refines each point once,
     * and a loop is stable before the points after it are refined. A loop always stabilizes, see `refineWhile`.
     *
     * When `isDischarging`, the body is one whose obligations the rewrite asserts: the atoms each expression that refreshes variables
     * asserts are recorded (see `resolveUseObligations`), and the expression is refined again from the heap flowing into it with the
     * guards on these atoms resolved, as they hold from then on, unless it is in the right operand of a `&&`, `||` or `==>`, which may
     * not run. A callee entered from a call is not: its heap also holds the elements its caller knows, so that it has atoms its own
     * rewrite does not assert.
     *
     * {{{
     *   y --> @r,  @r --> {k != m ? o : p},  z --> @p,  @p --> p    ==>    y.f = e, asserting k != m:    @r --> o,  o.f --> @e
     * }}}
     */
    private def refineBody(analysis: HeapApproximationAnalysis, isDischarging: Boolean)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val start = graph.points(graph.transitions(graph.entrypoint).head)
      val conditional = graph.points.values.toSeq
        .flatMap(point => point.e match {
          case And(conjuncts) => conjuncts.tail
          case Or(disjuncts) => disjuncts.tail
          case Implies(_, right) => Seq(right)
          case _ => Seq.empty
        })
        .flatMap(operand => exprOps.collect[ExpressionID](inner => OrderedSet(ExpressionID(inner)))(operand))
        .toOrderedSet

      HeapApproximationGraphFixpointRunner.forward(graph, Seq(start), analysis)((analysis, point) => {
        val newAnalysis = if (isDischarging) refineDischarged(analysis, point, isNarrowing = !conditional(point.id)) else refineExpression(analysis, point)
        val changed = newAnalysis.heapAt.get(point.id) != analysis.heapAt.get(point.id)

        (newAnalysis, changed)
      })
    }

    private def refineDischarged(analysis: HeapApproximationAnalysis, point: ProgramPoint, isNarrowing: Boolean)(using symbols: Symbols): HeapApproximationAnalysis = {
      val refined = refineExpression(analysis, point)
      val obligations = refined.resolveUseObligations(point)
      val recorded = if (obligations.isEmpty) refined.obligationsAt - point.id else refined.obligationsAt.updated(point.id, obligations)

      if (obligations.isEmpty || !isNarrowing) {
        return refined.copy(obligationsAt = recorded)
      }

      val parents = analysis.graph.parentsOf(point).toSeq.map(_.id)
      val discharged = parents.foldLeft(analysis.heapAt)((heapAt, parent) => heapAt.updatedWith(parent)(_.map(_.withDischarged(obligations))))
      val narrowed = refineExpression(analysis.copy(heapAt = discharged), point)

      narrowed.copy(
        heapAt = parents.foldLeft(narrowed.heapAt)((heapAt, parent) => heapAt.updatedWith(parent)(_ => analysis.heapAt.get(parent))),
        obligationsAt = recorded
      )
    }

    /** Refines `point` according to the kind of its expression. */
    private def refineExpression(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      point.e match {
        case _ if point.id == analysis.graph.exitpoint => refineExit(analysis, point)

        case e: IfExpr => refineIf(analysis, point, e)
        case e: While  => refineWhile(analysis, point, e)

        case e: Let    => refineLet(analysis, point, e)
        case e: LetVar => refineLetVar(analysis, point, e)
        case e: LetRec => refineLetRec(analysis, point, e)

        case e @ ParameterWriteBack(_)    => refineWriteBack(analysis, point, e)
        case e: Assignment       => refineAssignment(analysis, point, e)
        case e: FieldAssignment  => refineFieldAssignment(analysis, point, e)
        case e: ArrayUpdate      => refineArrayUpdate(analysis, point, e)
        case e: MutableMapUpdate => refineMutableMapUpdate(analysis, point, e)

        case e: Block  => refineBlock(analysis, point, e)
        case e: Lambda => refineLambda(analysis, point, e)

        case _: And | _: Or | _: Not | _: Implies => refineUntracked(analysis, point)

        case e: FunctionInvocation => refineInvocation(analysis, point, e)
        case e: ApplyLetRec        => refineApplyLetRec(analysis, point, e)
        case e: Application        => refineApplication(analysis, point, e)
        case e: ArraySelect        => refineArraySelect(analysis, point, e)
        case e: MutableMapApply    => refineMutableMapApply(analysis, point, e)

        case e if isImmutableCollection(e.getType) => refineUntracked(analysis, point)
        case e if !symbols.isMutableType(e.getType) => refineUntracked(analysis, point)

        case e: FreshCopy => refineExternal(analysis, point)
        case e: Snapshot  => refineExternal(analysis, point)

        case e: Variable      => refineVariable(analysis, point, e)
        case e: ClassSelector => refineClassSelector(analysis, point, e)
        case e: TupleSelect   => refineTupleSelect(analysis, point, e)

        case e: ClassConstructor => refineClassConstructor(analysis, point, e)
        case e: Tuple            => refineTuple(analysis, point, e)

        case e: FiniteArray  => refineFiniteArray(analysis, point, e)
        case e: LargeArray   => refineLargeArray(analysis, point, e)
        case e: ArrayUpdated => refineArrayUpdated(analysis, point, e)

        case e: MutableMapWithDefault => refineMutableMapWithDefault(analysis, point, e)
        case e: MutableMapUpdated     => refineMutableMapUpdated(analysis, point, e)
        case e: MutableMapDuplicate   => refineMutableMapDuplicate(analysis, point, e)

        case e: Annotated    => refineAnnotated(analysis, point, e)
        case e: AsInstanceOf => refineAsInstanceOf(analysis, point, e)
        case e: Assert       => refineAssert(analysis, point, e)
        case e: Assume       => refineAssume(analysis, point, e)
        case e: Decreases    => refineDecreases(analysis, point, e)
        case e: Old          => refineOld(analysis, point, e)

        case e: Error  => refineError(analysis, point, e)
        case e: Choose => refineChoose(analysis, point, e)

        case e => throw UnsupportedConstructException(e)
      }
    }

    /** Whether values of `tpe` are sets or bags, which never hold mutable objects. */
    private def isImmutableCollection(tpe: Type)(using symbols: Symbols): Boolean = tpe.getType match {
      case _: SetType | _: BagType => true
      case _ => false
    }

    /** What storing `value` into a slot puts there: the location of its object, shared with the other holders of that object, or the location of the immutable value written at this site. */
    private def resolveContent(analysis: HeapApproximationAnalysis, heap: HeapPointApproximation, value: Expr)(using symbols: Symbols): (HeapReference, HeapPointApproximation) = {
      if (symbols.isMutableType(value.getType)) {
        return (analysis.resolveExpression(heap, value), heap)
      }

      val (location, registered) = heap.withImmutableLocation(ExpressionID(value))

      (ExactHeapReference(location), registered)
    }

    /** Passes the parent heap through: nothing is created.
     *
     * {{{
     *   H  ==>  H
     * }}}
     */
    private def refineUntracked(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap)
    }

    /** Joins the returning points and records what the function returns, keeping the conditions on the locals: a call drops them when it imports the result.
     *
     * {{{
     *   return a   ...   b      @exit --> o_a | o_b
     * }}}
     */
    private def refineExit(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val parents = graph.parentsOf(point).toSeq

      val parentHeaps = parents.flatMap(parent => analysis.heapAt.get(parent.id))
      val mergedHeap = HeapPointApproximation.merge(point.e, point.scope, parentHeaps)

      val returned = parents.map { parent =>
        val result = parent.e match {
          case Return(inner) => inner
          case e => e
        }

        mergedHeap.resolveResult(graph.exitOf(result))
      }

      val resultHeap = mergedHeap
        .withoutResults(graph.points.keySet)
        .withExpressionResult(point.e, HeapReference.union(returned))

      analysis.withHeap(point, resultHeap.finalize(point.scope))
    }

    /** Joins the two branches, making what they disagree on conditional on the condition.
     *
     * {{{
     *   then:  x --> a
     *   else:  x --> b    ==>    x --> c ? a : b
     *                            @if --> c ? @then : @else
     * }}}
     */
    private def refineIf(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: IfExpr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph

      def reaches(branch: Expr): Boolean =
        graph.parentsOf(point).exists(_.id == graph.exitOf(branch))

      def branchHeap(branch: Expr): HeapPointApproximation = {
        if (!reaches(branch)) {
          return HeapPointApproximation.empty(point.scope)
        }

        analysis
          .resolveHeapAt(graph.exitOf(branch))
          .finalize(point.scope)
      }

      val IfExpr(condition, thenn, elze) = e

      val thenHeap = branchHeap(thenn)
      val elzeHeap = branchHeap(elze)

      val mergedHeap = thenHeap.mergeWithCondition(e, condition, elzeHeap)

      val branchlessHeap = mergedHeap
        .withoutResults(thenn)
        .withoutResults(elze)

      if (!symbols.isMutableType(e.getType)) {
        return analysis.withHeap(point, branchlessHeap)
      }

      val thenResult = mergedHeap.resolveResult(graph.exitOf(thenn))
      val elzeResult = mergedHeap.resolveResult(graph.exitOf(elze))
      val result = (reaches(thenn), reaches(elze)) match {
        case (true, false) => thenResult
        case (false, true) => elzeResult
        case _ => HeapReference.conditional(condition, thenResult, elzeResult)
      }

      val finalHeap = branchlessHeap.withExpressionResult(e, result)

      analysis.withHeap(point, finalHeap)
    }

    /** Joins the loop entry with the previous iterations. The heap of the back edge goes one iteration further back: each object the
     * loop created is moved under the loop, the variables out of scope at the head are renamed in indices, conditions and atoms to
     * those standing for their previous iterations (see `HeapApproximationGraph.previousIterations`), after the conditions and guards on
     * both names are forgotten, keeping the targets of both sides: one name stands for the values of several iterations, and renaming
     * first would turn a guard comparing an index with its previous iteration into one comparing a name with itself. The iterations
     * that the same variables reach are then collapsed (see `collapseIterations`).
     *
     * The head always stabilizes. It keeps what it held before, as it joins its previous heap, and collapsing only merges objects,
     * so it can only grow. It is also bounded, as collapsing leaves at most one level per set of variables of each site.
     *
     * {{{
     *   entry:     x --> a
     *   back edge: x --> @n               (n created by the body)
     *   head:      x --> a | @n'          (n' is n, one iteration back)
     *   later:     x --> a | @n' | @n''   ==>    x --> a | #n    (x reaches both: #n is opaque)
     * }}}
     */
    private def refineWhile(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: While)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val backEdge = graph.exitOf(e.body)

      val entryHeaps = graph
        .parentsOf(point)
        .toSeq
        .filter(_.id != backEdge)
        .map(parent => analysis.resolveHeapAt(parent.id))

      val loopEntry = HeapPointApproximation.merge(e, point.scope, entryHeaps)
      val entryHeap = HeapPointApproximation
        .merge(e, point.scope, loopEntry +: analysis.heapAt.get(point.id).toSeq)
        .finalize(point.scope)

      val backHeap = analysis.resolveHeapAt(backEdge)

      if (backHeap.isEmpty) {
        return analysis.withHeap(point, entryHeap)
      }

      val previousIteration = ExpressionRegistry(ExpressionID(e))
      val previousLocals = graph.previousIterations(point.id)
      val previousNames = (previousLocals.keys ++ previousLocals.values).flatMap(exprOps.variablesOf).map(_.id).toOrderedSet
      val iterationHeap = backHeap.withoutResults(e)
      val shiftedHeap = iterationHeap
        .withRelocate(previousIteration, iterationHeap.created(loopEntry))
        .finalize(point.scope)
        .withoutConditionOn(previousNames)
        .withoutGuardOn(previousNames)
        .withSubstitution(previousLocals)
        .finalize(point.scope)

      val joinedHeap = HeapPointApproximation.merge(e, point.scope, Seq(entryHeap, shiftedHeap))
      val finalHeap = collapseIterations(joinedHeap, previousIteration).finalize(point.scope)

      analysis.withHeap(point, finalHeap)
    }

    /** Collapses the iterations of a loop that the same variables reach, until none are.
     *
     * Each object a loop repeats has a level under the opaque location of its site. An object created at a site, or the location of
     * its result, is at the number of iterations it went back, under the opaque location of the site in the loop. An original is at
     * the number of originals first seen at the same site that it is held through, under the opaque location of that site: it is not
     * moved, as a slot holds the same original in every iteration, but walking a structure reads the original of an original.
     *
     * When two levels, or a level and the existing opaque location, are reached by the same variables, that level and the deeper ones
     * are collapsed: merged into the shallowest when they are only locations (see `mergeLocations`), summarized by the opaque
     * location otherwise (see `summarize`).
     *
     * {{{
     *   x --> a | @n'' | @n'     ==>    x --> a | #n,  #n --> what @n'', @n' and their slots pointed to    (n creates a value)
     *   x --> a | @r'' | @r'     ==>    x --> a | @r',  @r' --> what @r'' and @r' pointed to              (r only reads)
     *   x --> o | @original(o.f) | @original(original(o.f).f)    ==>    x --> o | #r,  o.f --> #r    (both first seen at r)
     * }}}
     */
    @tailrec
    private def collapseIterations(heap: HeapPointApproximation, previousIteration: ExpressionRegistry): HeapPointApproximation = {
      def base(site: ExpressionID): ExpressionID = previousIteration.unrelocate(site).fold(site)(base)
      def level(site: ExpressionID): Int = previousIteration.unrelocate(site).fold(0)(level(_) + 1)

      def depth(original: HeapOriginalValue): Int = original.slot.owner match {
        case owner: HeapOriginalValue if owner.site == original.site => depth(owner) + 1
        case owner: HeapOriginalValue => depth(owner)
        case _ => 0
      }

      def reachedBy(reference: HeapReference, visited: Set[HeapObject]): Set[HeapObject] = reference.toSet.flatMap {
        case target if visited(target) => OrderedSet(target)
        case opaque: HeapOpaqueLocation => OrderedSet(opaque)
        case location: HeapLocation => reachedBy(heap.references(location), visited + location) + location
        case target => OrderedSet(target)
      }

      val reachers = heap.variables.toSeq
        .flatMap(variable => reachedBy(heap.references(variable), OrderedSet.empty).map(_ -> variable.identifier))
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

      def reachersOf(heapObjects: Iterable[HeapObject]): Set[Identifier] = heapObjects.flatMap(reachers).toOrderedSet

      def iteration(heapObject: HeapObject, site: ExpressionID): Seq[(HeapOpaqueLocation, Int, HeapObject)] =
        previousIteration.unrelocate(site).toSeq.map(_ => (HeapOpaqueLocation(previousIteration.relocate(base(site))), level(site), heapObject))

      val leveled = heap.objects.keySet.toSeq.flatMap {
        case instance: HeapInstance => iteration(instance, instance.site)
        case tuple: HeapTuple => iteration(tuple, tuple.site)
        case collection: HeapCollection => iteration(collection, collection.site)
        case location: HeapValueLocation => iteration(location, location.site)
        case original: HeapOriginalValue =>
          val opaque = HeapOpaqueLocation(original.site)

          Seq((opaque, depth(original), HeapOriginalLocation(original.slot)), (opaque, depth(original), original))

        case _ => Seq.empty
      }

      val repeated = leveled
        .orderedGroupMap(_._1)(entry => entry._2 -> entry._3)
        .toSeq
        .sortBy { case (opaque, _) => opaque.toString }
        .flatMap { case (opaque, objects) =>
          val levels = objects.orderedGroupMap(_._1)(_._2).toSeq.sortBy(_._1)
          val reached = levels.map { case (level, heapObjects) => level -> reachersOf(heapObjects) }

          def isRepeated(level: Int, held: Set[Identifier]): Boolean =
            (heap.contains(opaque) && reachersOf(Seq(opaque)) == held) || reached.exists { case (deeper, deeperHeld) => deeper > level && deeperHeld == held }

          reached.collectFirst { case (first, held) if isRepeated(first, held) => opaque -> levels.collect { case (level, heapObjects) if level >= first => heapObjects }.flatten }
        }
        .headOption

      if (repeated.isEmpty) {
        return heap
      }

      val (opaque, collapsed) = repeated.get

      if (!collapsed.exists(_.isValue) && !heap.contains(opaque)) {
        return collapseIterations(mergeLocations(heap, collapsed), previousIteration)
      }

      collapseIterations(summarize(heap, opaque, collapsed), previousIteration)
    }

    /** Merges `locations`, the levels of a site holding only locations, into the shallowest of them, the first: they hold objects that
     * existed before, and the merged location points to all they pointed to, but itself.
     */
    private def mergeLocations(heap: HeapPointApproximation, locations: Seq[HeapObject]): HeapPointApproximation = {
      val kept = locations.head
      val merged = heap.renamed(locations.map(location => location -> kept).toOrderedMap)
      val withoutItself = merged.references(kept).flatMap {
        case `kept` => NoHeapReference
        case target => ExactHeapReference(target)
      }

      merged.withReference(kept, withoutItself)
    }

    /** Summarizes `collapsed` by `opaque`, with the slots, element sets and originals of the values among them: the opaque location
     * points to all they and their slots pointed to.
     */
    private def summarize(heap: HeapPointApproximation, opaque: HeapOpaqueLocation, collapsed: Seq[HeapObject]): HeapPointApproximation = {
      @tailrec
      def originalsBelow(values: Set[HeapValue]): Set[HeapValue] = {
        val originals: Set[HeapValue] = heap.objects.keySet.collect { case original @ HeapOriginalValue(slot) if values(slot.owner) => original }

        if (originals.subsetOf(values)) {
          return values
        }

        originalsBelow(values ++ originals)
      }

      val values = originalsBelow(collapsed.collect { case value: HeapValue => value }.toOrderedSet)
      val slots = values.flatMap(heap.resolveSlots)
      val renaming: Map[HeapObject, HeapObject] =
        (collapsed ++ values ++ slots.map(HeapOriginalLocation(_)) ++ values.map(_.elements)).map(_ -> opaque).toOrderedMap

      val contents = HeapReference
        .union((collapsed.collect { case location: HeapLocation => location } ++ slots :+ opaque).map(heap.references(_)))
        .map(_.substitute(renaming))

      heap
        .withoutObject(slots)
        .renamed(renaming)
        .withLocation(opaque)
        .withReference(opaque, contents)
    }

    /** The block results in its last expression.
     *
     * {{{
     *   @{ ...; e } --> @e
     * }}}
     */
    private def refineBlock(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Block)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val cleared = heap.withoutResults(e)

      if (!symbols.isMutableType(e.getType)) {
        return analysis.withHeap(point, cleared)
      }

      val result = analysis.resolveExpression(heap, e.last)

      val refined = cleared
        .withExpressionResult(e, result)
        .withExpressionResult(e.last, result)

      analysis.withHeap(point, refined)
    }

    /** `val x = e`: see `refineDeclaration`. */
    private def refineLet(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Let)(using symbols: Symbols): HeapApproximationAnalysis =
      refineDeclaration(analysis, point, e.vd, e.value)

    /** `var x = e`: see `refineDeclaration`. */
    private def refineLetVar(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LetVar)(using symbols: Symbols): HeapApproximationAnalysis =
      refineDeclaration(analysis, point, e.vd, e.value)

    /** Declares `vd`, pointing to the result of `value`.
     *
     * {{{
     *   @e --> o    ==>    x --> o
     * }}}
     */
    private def refineDeclaration(analysis: HeapApproximationAnalysis, point: ProgramPoint, vd: ValDef, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val result = analysis.resolveExpression(heap, value)

      val refined = heap
        .withDeclareVariable(vd.id, result)
        .withoutResults(value)

      analysis.withHeap(point, refined)
    }

    /** Makes the variable point to the result of the assigned value.
     *
     * {{{
     *   x --> old    ==>    x --> o    (@e --> o)
     * }}}
     */
    private def refineAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assignment)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val result = analysis.resolveExpression(heap, e.value)

      val refined = heap
        .withAssignVariable(e.v.id, result)
        .withoutResults(e.value)

      analysis.withHeap(point, refined)
    }

    /** A write back of a copy changes nothing: the copy already shares its objects. */
    private def refineWriteBack(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assignment)(using symbols: Symbols): HeapApproximationAnalysis =
      refineUntracked(analysis, point)

    /** The variable results in what it points to.
     *
     * {{{
     *   x --> o    ==>    @x --> o
     * }}}
     */
    private def refineVariable(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Variable)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(e, heap.resolveVariable(e.id)))
    }

    /** Analyzes the lambda body once; the lambda itself is not tracked. */
    private def refineLambda(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Lambda)(using symbols: Symbols): HeapApproximationAnalysis = {
      if (analysis.functions.contains(ExpressionID(e.body))) {
        return refineUntracked(analysis, point)
      }

      val definition = LambdaFunctionDefinition(e)
      val function = LambdaFunctionAnalysis(definition, refineFunction(analysis, definition))
      function.ensureNoCapturedMutation()

      refineUntracked(analysis.withFunction(ExpressionID(e.body), function), point)
    }

    /** Analyzes each local function body once, knowing the local functions analyzed before it; the definitions themselves are not
     * tracked. The functions are analyzed by increasing number of local functions they reach, so that one that is not recursive is
     * analyzed before those that call it, which enter it.
     */
    private def refineLetRec(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LetRec)(using symbols: Symbols): HeapApproximationAnalysis = {
      val withBodies = e.fds.filter(fd => exprOps.deconstructSpecs(fd.fullBody)._2.isDefined)
      val visible = analysis.definitions.collect { case (id, local: LocalFunctionDefinition) => id -> local.fd } ++
        withBodies.map(fd => fd.id -> fd)

      val defined = withBodies
        .filterNot(fd => analysis.definitions.contains(fd.id))
        .foldLeft(analysis)((analysis, fd) => analysis.withDefinition(fd.id, LocalFunctionDefinition(fd, visible)))

      val functionsAnalysis = e.fds
        .flatMap(fd => defined.resolveLocalFunction(fd.id))
        .filterNot(definition => defined.functions.contains(ExpressionID(definition.body)))
        .sortBy(_.reachableCalls.size)
        .foldLeft(defined) { (analysis, definition) =>
          val function = LocalFunctionAnalysis(definition, refineFunction(analysis, definition))

          if (definition.isRecursive) {
            function.ensureNoCapturedMutation()
          }

          analysis.withFunction(ExpressionID(definition.body), function)
        }

      refineUntracked(functionsAnalysis, point)
    }

    /** A call to a top-level function: entered when its body is known and not recursive, summarized otherwise. */
    private def refineInvocation(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FunctionInvocation)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = analysis.resolveGlobalDefinition(e)
      val defined = analysis.withDefinition(e.id, definition)

      ensureDistinctArguments(defined, point)

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(defined, point)
      }

      if (!defined.isEntered(e)) {
        return refineExternal(defined, point)
      }

      refineCall(defined, point, definition)
    }

    /** A call to a local function: entered when known and not recursive, summarized otherwise. A call of immutable result is only
     * entered when the function mutates what its captured variables reach, whose effect the heap after it must show.
     */
    private def refineApplyLetRec(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ApplyLetRec)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = analysis.resolveLocalFunction(e.id)

      ensureDistinctArguments(analysis, point)
      if (!analysis.isEntered(e)) {
        definition.foreach(ensureNoReplacedCapturedElement(analysis, point, _))
      }

      val mutatesCaptures = analysis.resolveCapturedMutations(e).nonEmpty

      if (!symbols.isMutableType(e.getType) && (!mutatesCaptures || !analysis.isEntered(e))) {
        return refineUntracked(analysis, point)
      }

      definition match {
        case Some(entered) if analysis.isEntered(e) => refineCall(analysis, point, entered)
        case _ => refineExternal(analysis, point)
      }
    }

    /** A call to a lambda value: always summarized. */
    private def refineApplication(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Application)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureDistinctArguments(analysis, point)

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(analysis, point)
      }

      refineExternal(analysis, point)
    }

    /** Enters the callee with its parameters bound to the arguments, and imports its effects and result, without the conditions and the
     * guards on its locals, which the caller cannot name: each guard on them becomes the union of its sides, as at a scope exit. Each
     * element the call replaces is written as by `refineSlotAssignment`: the other elements of its collection the caller knows hold
     * what they did only if their index differs. An element of the caller the callee
     * forgot cannot be imported. Each argument designates one object in each case of its guards, which the callee keeps: the call relies
     * on neither case, and the write backs and capture refreshes after it on the atoms asserted before them (see
     * `resolveUseObligations`).
     *
     * {{{
     *   caller:  a --> o                      f(a), where def f(p) = { p.g = C(); p }
     *   callee:  p --> o,  o.g --> n
     *   after:   a --> o,  o.g --> n',  @f(a) --> o    (n' is n, relocated to the call)
     *
     *   caller:  a --> o,  o[k] --> l         g(a, m), where def g(p, j) = { p(j) = C() }
     *   after:   o[m] --> n',  o[k] --> {k != m ? l : n'}
     * }}}
     */
    private def refineCall(analysis: HeapApproximationAnalysis, point: ProgramPoint, definition: FunctionDefinition)(using symbols: Symbols): HeapApproximationAnalysis = {
      val e = point.e
      val Operator(args, _) = e: @unchecked

      val heap = analysis.resolveParentHeap(point)

      val capturedVariables = definition.capturedVariables.map(vd => heap.resolveVariable(vd.id))
      val arguments = args.map(analysis.resolveExpression(heap, _)) ++ capturedVariables

      if (arguments.exists(argument => heap.dereference(argument).isAmbiguous)) {
        throw UnimportableCallException(e)
      }

      val graph = definition.graph
      val scope = graph.pointAt(graph.entrypoint)
      val scopedHeap = heap.withScope(scope)

      val initialHeap = graph.parameters
        .zip(arguments)
        .foldLeft(scopedHeap) { case (heap, (vd, argument)) => heap.withReassignVariable(vd.id, argument) }
        .withRestriction(graph.parameters.map(_.id).toOrderedSet)

      val entryAnalysis = analysis.copy(graph = graph, heapAt = OrderedMap(graph.entrypoint -> initialHeap), obligationsAt = OrderedMap.empty)
      val resultAnalysis = refineBody(entryAnalysis, isDischarging = false)
      val resultHeap = resultAnalysis.resolveHeapAt(graph.exitpoint) match {
        case heap if !heap.isEmpty => heap
        case _ => initialHeap
      }

      val bindings = definition.params.zip(args).toOrderedMap
      val translatedResultHeap = resultHeap
        .withoutConditionOn(graph.localVariables)
        .withoutGuardOn(graph.localVariables)
        .withSubstitution(bindings.map((vd, arg) => (vd.toVariable: Expr) -> arg))

      val forgotten = initialHeap.objects.keySet.exists {
        case element: HeapElement => translatedResultHeap.contains(element.owner) && !translatedResultHeap.contains(element)
        case _ => false
      }

      if (forgotten) {
        throw UnimportableCallException(e)
      }

      val context = ExpressionRegistry(ExpressionID(e))
      val relocatedResultHeap = translatedResultHeap.withRelocate(context, translatedResultHeap.created(initialHeap))

      val importedHeap = heap
        .withOverride(relocatedResultHeap)
        .withExpressionResult(e, relocatedResultHeap.resolveResult(graph.exitpoint))

      val replaced = importedHeap.resolveReplacedElements(heap)
      val finalHeap = replaced.foldLeft(importedHeap) { (result, element) =>
        result.withSlotContent(ExpressionID(e), element, importedHeap.references(element))
      }

      analysis
        .copy(definitions = resultAnalysis.definitions)
        .withHeap(point, finalHeap)
    }

    /** Results in a fresh value whose content is unknown.
     *
     * {{{
     *   @e --> v    (v fresh)
     * }}}
     */
    private def refineExternal(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (value, registered) = heap.withValue(ExpressionID(point.e), point.e.getType)

      analysis.withHeap(point, registered.withExpressionResult(point.e, ExactHeapReference(value)))
    }

    /** `r.f`: see `refineSlotSelect`. */
    private def refineClassSelector(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ClassSelector)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotSelect(analysis, point, e.expr, FieldAccessor(e.selector))

    /** `r._i`: see `refineSlotSelect`. */
    private def refineTupleSelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: TupleSelect)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotSelect(analysis, point, e.tuple, TupleAccessor(e.index))

    /** `a(i)`: see `refineSlotSelect`. */
    private def refineArraySelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArraySelect)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.array)

      refineSlotSelect(analysis, point, e.array, ElementAccessor(e.index))
    }

    /** `m(k)`: see `refineSlotSelect`. */
    private def refineMutableMapApply(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapApply)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.map)

      refineSlotSelect(analysis, point, e.map, ElementAccessor(e.key))
    }

    /** Reads a slot of each value the receiver may be, sharing the location the slot points to. A slot no one assigned holds its
     * original, which the first read registers, as first seen there (see `HeapPointApproximation.withOriginal`). What the read
     * results in keeps the guards met on the way to the receiver. A read of immutable type is not tracked (see `refineUntracked`).
     *
     * {{{
     *   @r --> o,  o.f --> l                ==>    @r.f = l    (the read shares the location of the slot)
     *   @r --> o,  o.f unassigned           ==>    @r.f = @original(o.f),  @original(o.f) --> original(o.f)    (first seen at r)
     *   @r --> o1 | o2,  o1.f unassigned    ==>    @r.f --> @original(o1.f) | ...
     *   @r --> o,  o[k] unassigned,  o[m] --> l    ==>    o[k] --> {k != m ? @original(o[k]) : l},  @r(k) --> {k != m ? @original(o[k]) : l}
     *   @r --> {k != m ? o : p},  o.f --> l,  p.f --> l'    ==>    @r.f --> {k != m ? l : l'}
     * }}}
     */
    private def refineSlotSelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, receiver: Expr, accessor: HeapAccessor)(using symbols: Symbols): HeapApproximationAnalysis = {
      if (!symbols.isMutableType(point.e.getType)) {
        return refineUntracked(analysis, point)
      }

      val e = point.e
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, receiver)
      val owners = heap.dereference(ExactHeapReference(location))
      val values = owners.toSet.collect { case value: HeapValue => value }

      val withSlots = values.foldLeft(heap)((refined, owner) => refined.withRegisteredSlot(ExpressionID(e), HeapSlot(owner, accessor)))

      val contents = owners.flatMap {
        case owner: HeapValue => withSlots.references(HeapSlot(owner, accessor))
        case opaque: HeapOpaqueLocation => ExactHeapReference(opaque)
        case _ => NoHeapReference
      }

      analysis.withHeap(point, withSlots.withExpressionResult(e, contents))
    }

    /** `r.f = e`: see `refineSlotAssignment`. */
    private def refineFieldAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FieldAssignment)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotAssignment(analysis, point, e.obj, FieldAccessor(e.selector), e.value)

    /** `a(i) = e`: see `refineSlotAssignment`. */
    private def refineArrayUpdate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArrayUpdate)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.array)

      refineSlotAssignment(analysis, point, e.array, ElementAccessor(e.index), e.value)
    }

    /** `m(k) = e`: see `refineSlotAssignment`. */
    private def refineMutableMapUpdate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapUpdate)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.map)

      refineSlotAssignment(analysis, point, e.map, ElementAccessor(e.key), e.value)
    }

    /** Writes a slot of the receiver; when the receiver is conditional, each candidate is written only on its branch, keeping what
     * it held otherwise, its original first seen here if nothing assigned it (see `HeapPointApproximation.withOriginal`). When the
     * receiver is guarded, each candidate is likewise written only on the side of each guard where the receiver designates it,
     * keeping what its slot held on the other side: equal indices designate the same cell, not the same object. A slot of immutable type holds the locations of the immutable values that may
     * have been written to it, unguarded: writing through an exact receiver replaces them, otherwise adds to them.
     *
     * {{{
     *   @r --> o,         @e --> w    ==>    o.f --> w
     *   @r --> c ? o : p, @e --> w    ==>    o.f --> c ? w : @original(o.f),  p.f --> c ? @original(p.f) : w
     *   @r --> {k != m ? o : p},  @e --> w    ==>    o.f --> {k != m ? w : @original(o.f)},  p.f --> {k != m ? @original(p.f) : w}
     *   @r --> o,  o[k] --> l,  @e --> w    ==>    o[m] --> w,  o[k] --> {k != m ? l : w}    (writing o[m])
     * }}}
     */
    private def refineSlotAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, receiver: Expr, accessor: HeapAccessor, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, receiver)
      val owners = heap.dereference(ExactHeapReference(location))
      val values = owners.toSet.collect { case value: HeapValue => value }

      if (owners.isOpaque) {
        throw LoopSummaryException(point.e)
      }

      val (reference, stored) = resolveContent(analysis, heap, value)
      val refined = values.foldLeft(stored) { (heap, owner) =>
        val slot = HeapSlot(owner, accessor)
        val registered = heap.withRegisteredSlot(ExpressionID(point.e), slot)
        val held = registered.references(slot)

        def written(candidates: HeapReference): HeapReference = candidates match {
          case EqualityGuardedHeapReference(left, right, thenn, elze) =>
            HeapReference.guarded(left, right, written(thenn), written(elze))

          case ConditionalHeapReference(condition, thenn, elze) =>
            HeapReference.conditional(condition, written(thenn), written(elze))

          case other =>
            other.flatMap(candidate => if (candidate == owner) reference else held)
        }

        val content = owners match {
          case _ if !slot.isImmutable => written(owners)
          case ExactHeapReference(_) => reference
          case _ => held.union(reference)
        }

        registered.withSlotContent(ExpressionID(point.e), slot, content)
      }

      analysis.withHeap(point, refined)
    }

    /** `C(a, b)`: see `refineConstructor`. */
    private def refineClassConstructor(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ClassConstructor)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.ct.tcd.fields.map(vd => FieldAccessor(vd.id)).zip(e.args))

    /** `(a, b)`: see `refineConstructor`. */
    private def refineTuple(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Tuple)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.exprs.zipWithIndex.map((component, index) => TupleAccessor(index + 1) -> component))

    /** `Array(a, b)`: see `refineConstructor`. */
    private def refineFiniteArray(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FiniteArray)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.elems.zipWithIndex.map((element, index) => ElementAccessor(Int32Literal(index)) -> element))

    /** `Array.fill(n)(d)` with some elements given: see `refineConstructor`. */
    private def refineLargeArray(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LargeArray)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureFreshDefault(analysis, point, e.default)

      refineConstructor(analysis, point, e.elems.toSeq.map((index, element) => ElementAccessor(Int32Literal(index)) -> element))
    }

    /** A new map with a default: see `refineExternal`. */
    private def refineMutableMapWithDefault(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapWithDefault)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Creates a fresh value whose slots point to the results of `components`.
     *
     * {{{
     *   @a --> x,  @b --> y    ==>    n.f1 --> x,  n.f2 --> y,  @C(a, b) --> n    (n fresh)
     * }}}
     */
    private def refineConstructor(analysis: HeapApproximationAnalysis, point: ProgramPoint, components: Seq[(HeapAccessor, Expr)])(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (value, registered) = heap.withValue(ExpressionID(point.e), point.e.getType)
      val initialized = components.foldLeft(registered) { case (heap, (accessor, component)) =>
        val (content, stored) = resolveContent(analysis, heap, component)
        stored.withSlotContent(ExpressionID(point.e), HeapSlot(value, accessor), content)
      }

      analysis.withHeap(point, initialized.withExpressionResult(point.e, ExactHeapReference(value)))
    }

    /** `a.updated(i, e)`: see `refineCollectionUpdated`. */
    private def refineArrayUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArrayUpdated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineCollectionUpdated(analysis, point, e.array, e.index, e.value)

    /** `m.updated(k, e)`: see `refineCollectionUpdated`. */
    private def refineMutableMapUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapUpdated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineCollectionUpdated(analysis, point, e.map, e.key, e.value)

    /** Creates a fresh collection sharing the elements of the source, then writes one element of its own. The copy is another
     * collection: the elements of the source are not its twins, and keep what they held.
     *
     * {{{
     *   s --> s*,  @e' --> w    ==>    s --> s* | n*,  n --> s* | n*,  n[i] --> w,  @e --> n    (n fresh)
     * }}}
     */
    private def refineCollectionUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, source: Expr, index: Expr, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val e = point.e
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, source)

      if (heap.dereference(ExactHeapReference(location)).isOpaque) {
        throw LoopSummaryException(e)
      }

      if (CallResult.isWithin(value)) {
        return analysis.withHeap(point, heap.withExpressionResult(e, ExactHeapReference(location)))
      }

      val (collection, registered) = heap.withCollection(ExpressionID(e), e.getType)

      if (!hasMutableElements(e)) {
        return analysis.withHeap(point, registered.withExpressionResult(e, ExactHeapReference(collection)))
      }

      val sources = heap.resolveValues(location)
      val withSources = sources.foldLeft(registered)(_.withElements(_))
      val elements = sources.foldLeft(withSources.references(collection))((elements, source) => elements.union(withSources.references(source)))
      val (reference, stored) = resolveContent(analysis, withSources, value)
      val shared = (sources + collection).foldLeft(stored)((heap, shared) => heap.withReference(shared, elements))
      val updated = shared.withSlotContent(ExpressionID(e), HeapElement(collection, ElementAccessor(index)), reference)

      analysis.withHeap(point, updated.withExpressionResult(e, ExactHeapReference(collection)))
    }

    /** Creates a fresh map sharing the elements of the source.
     *
     * {{{
     *   m --> m*    ==>    m --> m* | n*,  n --> m* | n*,  @e --> n    (n fresh)
     * }}}
     */
    private def refineMutableMapDuplicate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapDuplicate)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (collection, registered) = heap.withCollection(ExpressionID(e), e.getType)

      if (!hasMutableElements(e)) {
        return analysis.withHeap(point, registered.withExpressionResult(e, ExactHeapReference(collection)))
      }

      val location = analysis.resolveLocation(heap, e.map)

      if (heap.dereference(ExactHeapReference(location)).isOpaque) {
        throw LoopSummaryException(e)
      }

      val sources = heap.resolveValues(location)
      val withSources = sources.foldLeft(registered)(_.withElements(_))
      val elements = sources.foldLeft(withSources.references(collection))((elements, source) => elements.union(withSources.references(source)))
      val shared = (sources + collection).foldLeft(withSources)((heap, shared) => heap.withReference(shared, elements))

      analysis.withHeap(point, shared.withExpressionResult(e, ExactHeapReference(collection)))
    }

    /** Whether the elements of the collection `e` are mutable. */
    private def hasMutableElements(e: Expr)(using symbols: Symbols): Boolean = e.getType.getType match {
      case ArrayType(base) => symbols.isMutableType(base)
      case MutableMapType(_, to) => symbols.isMutableType(to)
      case _ => false
    }

    /** An annotation: see `refineInner`. */
    private def refineAnnotated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Annotated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** A cast shares the location of its operand, which from then on only points to what can be of the cast type: as casts are
     * checked, the rest is not the object it stands for. So do the locations it points to, down to the values, as each stands for
     * that same object; an opaque location stands for several, and keeps what it points to.
     *
     * {{{
     *   @inner --> o1 | @l,  @l --> o2 | o3    ==>    @inner --> o1 | @l,  @l --> o2,  @e = @inner    (o3 cannot be of the cast type)
     *   @inner --> o1 | @l,  @l --> o3         ==>    @inner --> o1,  @e = @inner
     * }}}
     */
    private def refineAsInstanceOf(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: AsInstanceOf)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      if (!symbols.isMutableType(e.expr.getType)) {
        return refineInner(analysis, point, e.expr)
      }

      def narrow(narrowing: HeapPointApproximation, location: HeapLocation, visited: Set[HeapLocation]): HeapPointApproximation = {
        if (location.isOpaque || visited(location)) {
          return narrowing
        }

        val inner = narrowing.references(location).toSet.collect { case inner: HeapLocation => inner }
        val narrowedInner = inner.foldLeft(narrowing)((narrowing, inner) => narrow(narrowing, inner, visited + location))

        def isEmptied(inner: HeapLocation): Boolean =
          heap.dereference(ExactHeapReference(inner)).toSet.nonEmpty && narrowedInner.dereference(ExactHeapReference(inner)).toSet.isEmpty

        val narrowed = narrowedInner.references(location).flatMap {
          case value: HeapValue if !value.canBe(e.tpe) => NoHeapReference
          case inner: HeapLocation if isEmptied(inner) => NoHeapReference
          case target => ExactHeapReference(target)
        }

        narrowedInner.withReference(location, narrowed)
      }

      val narrowedHeap = narrow(heap, analysis.resolveLocation(heap, e.expr), OrderedSet.empty)

      analysis.withHeap(point, narrowedHeap.withExpressionResult(e, analysis.resolveExpression(narrowedHeap, e.expr)))
    }

    /** An assertion: see `refineInner`. */
    private def refineAssert(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assert)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** An assumption: see `refineInner`. */
    private def refineAssume(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assume)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** A measure: see `refineInner`. */
    private def refineDecreases(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Decreases)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** An `old` outside a postcondition, which a later phase rejects: see `refineExternal`. */
    private def refineOld(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Old)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Results in the result of `inner`.
     *
     * {{{
     *   @inner --> o    ==>    @e --> o
     * }}}
     */
    private def refineInner(analysis: HeapApproximationAnalysis, point: ProgramPoint, inner: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(point.e, analysis.resolveExpression(heap, inner)))
    }

    /** An error results in nothing.
     *
     * {{{
     *   @e --> (nothing)
     * }}}
     */
    private def refineError(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Error)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(e, NoHeapReference))
    }

    /** A `choose`: see `refineExternal`. */
    private def refineChoose(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Choose)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Rejects a collection that other objects may also point to. */
    private def ensureUnshared(analysis: HeapApproximationAnalysis, point: ProgramPoint, collection: Expr)(using symbols: Symbols): Unit = {
      if (!symbols.isMutableType(collection.getType)) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      if (heap.resolveObjectGraph(analysis.resolveLocation(heap, collection)).isShared) {
        throw SharedCollectionException(collection)
      }
    }

    /** Rejects arguments, or captured variables, that reach a common object or that are not trees where every guard holds its
     * `thenn`. Where they do only when `k == m` for an atom `k != m`, with the elements at `k` and `m` made one, the atom is asserted
     * before the call instead (see `resolveUseObligations`): two elements told apart only by a guard are then one element, rather than
     * two elements sharing what they hold.
     */
    private def ensureDistinctArguments(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): Unit = {
      val (args, captured) = analysis.resolveDistinctArguments(point)

      args.foreach(ensureUnshared(analysis, point, _))

      analysis.resolveSharedArguments(analysis.resolveParentHeap(point).withDistinctIndices, args, captured)
        .foreach(facts => throw SharedArgumentException(point.e, facts))
    }

    /** Rejects a summarized call to `definition` that may replace an element of a captured collection whose elements are known at the
     * call, as its effect does not reach the heap of the caller. An entered call imports what it replaces (see `refineCall`).
     */
    private def ensureNoReplacedCapturedElement(analysis: HeapApproximationAnalysis, point: ProgramPoint, definition: LocalFunctionDefinition)(using symbols: Symbols): Unit = {
      val replacing = analysis.functions.get(ExpressionID(definition.body)).toSeq.flatMap(_.resolveCapturedReplacements)

      if (replacing.isEmpty) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      replacing.foreach { identifier =>
        heap.resolveObjectGraph(HeapVariable(identifier)).targets.values.foreach { collection =>
          val known = heap.resolveElements(collection).filter(element => !element.isImmutable)

          if (known.nonEmpty) {
            throw ReplacedElementException(point.e, Seq(
              s"it may replace an element of ${collection.asString}, which `${identifier.name}` reaches",
              s"${known.map(_.asString).sorted.mkString(" and ")} may be the same element"
            ))
          }
        }
      }
    }

    /** Rejects a mutable array default that is not a fresh value. */
    private def ensureFreshDefault(analysis: HeapApproximationAnalysis, point: ProgramPoint, default: Expr)(using symbols: Symbols): Unit = {
      if (!symbols.isMutableType(default.getType)) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      if (!heap.isFresh(analysis.resolveLocation(heap, default))) {
        throw NonFreshDefaultException(default)
      }
    }
  }
}
