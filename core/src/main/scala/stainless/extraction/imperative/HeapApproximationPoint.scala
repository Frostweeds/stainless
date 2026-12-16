/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec
import scala.util.control.NoStackTrace

/** A question a heap cannot answer, with the facts that tell why. */
sealed abstract class HeapError extends Exception with NoStackTrace {
  /** Why the heap cannot answer, as a user reads it, one fact per line. */
  def facts: Seq[String]

  override def getMessage: String = facts.mkString("\n")
}

trait HeapApproximationPoints extends HeapApproximations {
  import s._

  /** A value that one of its own slots reaches back. */
  case class CyclicReach(slot: HeapSlot, value: HeapValue) extends HeapError {
    def facts: Seq[String] = {
      if (slot.owner == value) {
        return Seq(s"${value.asString} reaches itself through its ${slot.kind} `${slot.label}`")
      }

      Seq(s"${slot.asString} reaches ${value.asString} back")
    }
  }

  /** A value that two slots of a same value both reach. */
  case class SharedReach(first: HeapSlot, second: HeapSlot, reached: HeapValue) extends HeapError {
    def facts: Seq[String] = {
      val Seq(left, right) = Seq(first, second).sortBy(_.label)
      val slots =
        if (left.kind == right.kind) s"the ${left.kind}s `${left.label}` and `${right.label}`"
        else s"the ${left.kind} `${left.label}` and the ${right.kind} `${right.label}`"

      Seq(s"$slots of ${first.owner.asString} both reach ${reached.asString}")
    }
  }

  /** An opaque location that hides part of a graph. */
  case class OpaqueInside(location: HeapOpaqueLocation) extends HeapError {
    def facts: Seq[String] = Seq(s"part of it is ${location.asString}")
  }

  /** An opaque location that `reached` may be reached from, which the variables `holders` hold otherwise: the paths through it cannot
   * be listed.
   */
  case class OpaqueAbove(location: HeapOpaqueLocation, reached: Seq[HeapValue], holders: Seq[HeapVariable]) extends HeapError {
    def facts: Seq[String] = {
      val subject = reached.map(_.asString).toSeq.distinct.sorted.mkString(" and ")
      val relation = s"may also be reached from ${location.asString}"

      if (holders.isEmpty) {
        return Seq(s"$subject $relation")
      }

      Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} ${if (holders.size == 1) "holds" else "hold"} $subject", s"it $relation")
    }
  }

  /** An element that `reached` is reachable from, which the variables `holders` hold otherwise, and whose elements the collections
   * `sharers` point to too: whether they hold it cannot be told.
   */
  case class HiddenElement(element: HeapElement, reached: Seq[HeapValue], holders: Seq[HeapVariable], sharers: Seq[HeapValue]) extends HeapError {
    def facts: Seq[String] = {
      val isOriginal = reached match {
        case Seq(HeapOriginalValue(slot)) => slot == element
        case _ => false
      }
      val subject = reached.map(_.asString).toSeq.distinct.sorted.mkString(" and ")
      val relation = if (isOriginal) s"is held by ${element.asString}" else s"is reachable from ${element.asString}"
      val shared = s"${element.owner.elements.asString} are also those of ${sharers.map(_.asString).toSeq.distinct.sorted.mkString(" and ")}, so which of them holds it cannot be told"

      if (holders.isEmpty) {
        return Seq(s"$subject $relation", shared)
      }

      Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} ${if (holders.size == 1) "holds" else "hold"} $subject", s"it $relation too", shared)
    }
  }

  /** A path whose step `step`, counted from its variable, may denote any of `alternatives`. */
  case class AmbiguityError(dependency: HeapTargetDependency, step: Int, alternatives: Seq[HeapValue]) extends HeapError {
    def facts: Seq[String] = Seq(
      s"${HeapAccessor.asString(dependency.variable, dependency.accessors.take(step))} may denote ${alternatives.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
      s"so whether ${dependency.asString} holds ${dependency.target.asString} cannot be told"
    )
  }

  /** The part of a heap that `root` reaches: the registered objects reached from it, and their references. */
  case class HeapObjectGraph(root: HeapObject, objects: Set[HeapObject], references: HeapReferences) {
    /** The slots of each value of the graph: its fields, tuple components or elements. */
    private lazy val slots: Map[HeapValue, Seq[HeapSlot]] =
      objects.toSeq
        .collect { case slot: HeapSlot => slot.owner -> slot }
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

    /** The slots registered under each object: the slots of a value, or the elements of an element set. */
    private lazy val children: Map[HeapObject, Seq[HeapSlot]] =
      objects.toSeq
        .collect { case slot: HeapSlot => slot.parent -> slot }
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

    /** Every value the graph reaches, with the conditions under which it does. */
    lazy val targets: HeapTargetSet = {
      def reachFrom(value: HeapValue, visiting: Set[HeapValue]): HeapTargetSet = {
        if (visiting(value)) {
          return HeapTargetSet(OrderedSet.empty)
        }

        val children = HeapTargetSet.from(slots(value).flatMap(resolveTargets(_).targets))
        val reached = children.flatMap(child => reachFrom(child, visiting + value))

        HeapTargetSet.from(HeapTargetSet.of(value).targets ++ reached.targets)
      }

      resolveTargets(root).flatMap(reachFrom(_, OrderedSet.empty))
    }

    /** Whether an opaque location hides part of the graph. */
    lazy val isOpaque: Boolean = objects.exists(_.isOpaque)

    /** Whether a collection of the graph shares its elements with another one. */
    lazy val isShared: Boolean = targets.values.exists(value => references(value).toSet.size > 1)

    private lazy val treeErrors: LazyList[HeapError] = {
      val opaque = LazyList.from(objects).collect { case location: HeapOpaqueLocation => OpaqueInside(location) }
      val entangled = LazyList.from(targets.targets).flatMap { target =>
        val reachable = slots(target.value).map(slot => slot -> subgraph(slot).targets.restrict(target.conditions))

        val cyclic = reachable.collect { case (slot, reached) if reached.values.contains(target.value) => CyclicReach(slot, target.value) }
        val overlapping = reachable.combinations(2).flatMap { case Seq((first, firstReached), (second, secondReached)) =>
          firstReached.intersect(secondReached).values.map(SharedReach(first, second, _))
        }

        cyclic ++ overlapping
      }

      opaque #::: entangled
    }

    /** Whether what `root` reaches is a tree: no value reaches itself, no two slots of a value reach a common object, and no opaque location hides part of it. */
    lazy val isTree: Boolean = treeErrors.isEmpty

    /** Throws why what `root` reaches is not a tree, if it is not. */
    def ensureIsTree(): Unit = treeErrors.sortBy(_.getMessage).headOption.foreach(error => throw error)

    /** The part of this graph that `root` reaches. */
    def subgraph(root: HeapObject): HeapObjectGraph = copy(root = root)

    /** This graph cut down to what it shares with `other`, which its root may hold instead: the slots both have, each holding the
     * intersection of what they hold there, and the least upper bound of both types. A collection keeps none of its elements.
     */
    def intersect(other: HeapObjectGraph)(using symbols: Symbols): HeapObjectGraph = {
      val nothing = (OrderedSet.empty[HeapObject], OrderedMap.empty[HeapValue, Type])

      def typeOf(content: HeapObject): Type = content match {
        case value: HeapValue => value.resolveType
        case _ => Untyped
      }

      def counterpartOf(counterpart: HeapObject, slot: HeapSlot): Option[HeapSlot] = counterpart match {
        case value: HeapValue => Some(HeapSlot(value, slot.accessor)).filter(other.objects)
        case _ => None
      }

      def merge(first: (Set[HeapObject], Map[HeapValue, Type]), second: (Set[HeapObject], Map[HeapValue, Type])): (Set[HeapObject], Map[HeapValue, Type]) = {
        val types = second._2.foldLeft(first._2) { case (types, (value, tpe)) =>
          types.updated(value, types.get(value).fold(tpe)(symbols.leastUpperBound(_, tpe)))
        }

        (first._1 ++ second._1, types)
      }

      def lostFrom(content: HeapObject, counterpart: HeapObject): (Set[HeapObject], Map[HeapValue, Type]) = content match {
        case collection: HeapValue if objects(collection.elements) =>
          (reachable(collection) - collection - collection.elements, OrderedMap.empty)

        case value: HeapValue =>
          val widened = (OrderedSet.empty[HeapObject], OrderedMap(value -> symbols.leastUpperBound(value.resolveType, typeOf(counterpart))))

          slots(value)
            .map { slot =>
              counterpartOf(counterpart, slot).fold((reachable(slot), OrderedMap.empty[HeapValue, Type])) { otherSlot =>
                contentsOf(slot).toSeq
                  .flatMap(content => other.contentsOf(otherSlot).toSeq.map(lostFrom(content, _)))
                  .foldLeft(nothing)(merge)
              }
            }
            .foldLeft(widened)(merge)

        case _ => nothing
      }

      val (lost, types) = contentsOf(root).toSeq
        .flatMap(content => other.contentsOf(other.root).toSeq.map(lostFrom(content, _)))
        .foldLeft(nothing)(merge)
      val widened: Map[HeapObject, HeapObject] = types.collect {
        case (instance: HeapInstance, tpe) if instance.tpe != tpe => instance -> instance.copy(tpe = tpe)
        case (tuple: HeapTuple, tpe) if tuple.tpe != tpe => tuple -> tuple.copy(tpe = tpe)
      }

      without(lost).renamed(widened)
    }

    /** What `source` holds once locations are followed. */
    private def contentsOf(source: HeapObject): Set[HeapObject] = source match {
      case value: HeapValue => OrderedSet(value)
      case location: HeapLocation => references.dereference(ExactHeapReference(location)).toSet
      case holder => references.dereference(references(holder)).toSet
    }

    /** The objects of this graph that `node` reaches, through references and slots, itself included. */
    private def reachable(node: HeapObject): Set[HeapObject] = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ references(node).toSet.filter(objects) ++ children(node), reached + node)
      }

      reach(List(node), OrderedSet.empty)
    }

    /** This graph without `removed`, nor the references to them. */
    private def without(removed: Set[HeapObject]): HeapObjectGraph =
      copy(objects = objects -- removed, references = references.prune(removed))

    /** This graph with its objects replaced as given by `substitution`. */
    private def renamed(substitution: Map[HeapObject, HeapObject]): HeapObjectGraph =
      HeapObjectGraph(root.substitute(substitution), objects.map(_.substitute(substitution)), references.substitute(substitution))

    /** What `root` points to, then what is reached from there through `accessors`, step by step. */
    def resolvePath(accessors: Seq[HeapAccessor]): HeapTargetSet =
      accessors.foldLeft(resolveTargets(root)) { (owners, accessor) =>
        owners.flatMap(owner => resolveTargets(HeapSlot(owner, accessor)))
      }

    /** What `source` points to, directly or through locations. */
    private def resolveTargets(source: HeapObject): HeapTargetSet = source match {
      case value: HeapValue => HeapTargetSet.of(value)
      case _ => references.dereference(references(source)).toTargets
    }
  }

  /** A path from `variable` to `target`, through `slots`, each read from the value the step before holds, under `condition`. */
  case class HeapTargetDependency(variable: Identifier, slots: Seq[HeapSlot], target: HeapObject, condition: HeapTargetCondition) {
    /** The steps of the path from its variable. */
    def accessors: Seq[HeapAccessor] = slots.map(_.accessor)

    /** The path, as written in the source. */
    def asString: String = HeapAccessor.asString(variable, accessors)

    /** The values the path goes through or ends at. */
    def values: Set[HeapValue] = target match {
      case value: HeapValue => slots.map(_.owner).toOrderedSet + value
      case _ => slots.map(_.owner).toOrderedSet
    }

    /** Whether `other` starts with this path: the same variable, then the accessors of this path. */
    def isPrefixOf(other: HeapTargetDependency): Boolean =
      variable == other.variable && other.accessors.startsWith(accessors)

    /** Whether `heapObject` is on this path: a value it goes through or ends at, its variable, or a slot it goes through. */
    def isReachable(heapObject: HeapObject): Boolean = heapObject match {
      case value: HeapValue => values(value)
      case HeapVariable(identifier) => variable == identifier
      case slot: HeapSlot => slots.contains(slot)
      case _ => false
    }
  }

  /** All the paths to some objects. */
  type HeapTargetDependencySet = Set[HeapTargetDependency]

  /** The part of `heap` above `graph`: the paths from the variables to each object of `graph`, each under a single conjunction.
   *
   * A value is reached through any location that may hold it: a step that may also hold other values makes the path ambiguous (see
   * `isAmbiguous`). A location is reached only where it is designated exactly, through steps that are not ambiguous, so that the
   * paths to it hold the same object. A slot is reached through its owner, and an element set through the collections pointing to it.
   */
  class HeapObjectDependencyGraph(heap: HeapPointApproximation, graph: HeapObjectGraph) {
    /** The objects of `graph` and those above them: what points to each, the parent of each slot. */
    lazy val objects: Set[HeapObject] = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ sourcesOf(node), reached + node)
      }

      reach(graph.objects.toList, OrderedSet.empty)
    }

    /** The paths to every object of `graph`. Throws `OpaqueAbove` when an opaque location is above one of them, as the paths through
     * it cannot be listed, and `HiddenElement` when one is reached through an element that a collection other than its owner points
     * to, as whether that collection sees it cannot be told.
     */
    lazy val dependencies: HeapTargetDependencySet = resolveDependencies.getOrElse(throw obstacle)

    /** Whether some step of `dependency` may hold other values than the one the path goes through, under its condition. */
    def isAmbiguous(dependency: HeapTargetDependency): Boolean = ambiguityOf(dependency).isDefined

    /** Throws why `dependency` is ambiguous, if it is. */
    def ensureNotAmbiguous(dependency: HeapTargetDependency): Unit = ambiguityOf(dependency).foreach(error => throw error)

    /** The paths to the values of `targets`, each under its own condition and one under which `targets` holds the value it ends at. */
    def dependenciesOn(targets: HeapTargetSet): Seq[HeapTargetDependency] =
      dependencies.toSeq.flatMap { dependency =>
        dependency.target match {
          case value: HeapValue =>
            targets.conditionsOf(value).toSeq
              .filterNot(dependency.condition.isDisjoint)
              .map(condition => dependency.copy(condition = dependency.condition.and(condition)))

          case _ =>
            Seq.empty
        }
      }

    private def ambiguityOf(dependency: HeapTargetDependency): Option[AmbiguityError] = {
      val holders = HeapVariable(dependency.variable) +: dependency.slots
      val held = dependency.slots.map(_.owner) :+ dependency.target

      holders.zip(held).zipWithIndex.view
        .collect { case ((holder, _: HeapValue), step) => step -> heap.dereference(heap.references(holder)).toTargets.restrict(OrderedSet(dependency.condition)) }
        .collectFirst { case (step, targets) if !targets.isDisjoint => AmbiguityError(dependency, step, targets.values.toSeq) }
    }

    private def obstacle: HeapError = {
      def variablesHolding(values: Seq[HeapValue]): Seq[HeapVariable] =
        heap.variables.toSeq.filter(variable => heap.resolveValues(variable).exists(values.contains))

      val reached = graph.targets.values.toOrderedSet
      val opaque = objects.toSeq
        .flatMap(sourcesOf)
        .collect { case location: HeapOpaqueLocation => OpaqueAbove(location, reached.toSeq, variablesHolding(reached.toSeq)) }

      val hidden = objects.toSeq.collect { case element: HeapElement if isHidden(element) =>
        val fromElement = heap.resolveObjectGraph(element).targets.values.filter(reached).toSeq
        val held = if (fromElement.isEmpty) reached.toSeq else fromElement

        HiddenElement(element, held, variablesHolding(held), sharersOf(element))
      }

      opaque.sortBy(_.getMessage).headOption
        .orElse(hidden.sortBy(_.getMessage).headOption)
        .getOrElse(throw new IllegalStateException(s"the dependencies of ${graph.root} fail with no obstacle above it"))
    }

    private def resolveDependencies: Option[HeapTargetDependencySet] = {
      if (objects.exists(node => sourcesOf(node).exists(_.isOpaque))) {
        return None
      }

      graph.objects.foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, heapObject) =>
        for {
          dependencies <- found
          reached <- dependenciesOf(heapObject)
        } yield dependencies ++ reached
      }
    }

    private def sourcesOf(node: HeapObject): Set[HeapObject] = node match {
      case slot: HeapSlot => OrderedSet(slot.parent)
      case _ => heap.references.sourcesOf(node)
    }

    private def dependenciesOf(heapObject: HeapObject): Option[HeapTargetDependencySet] = heapObject match {
      case variable @ HeapVariable(identifier) =>
        Some(OrderedSet(HeapTargetDependency(identifier, Seq.empty, variable, HeapTargetCondition.always)))

      case value: HeapValue =>
        valueDependencies(value, OrderedSet.empty)

      case element: HeapElement if isHidden(element) =>
        None

      case slot: HeapSlot =>
        valueDependencies(slot.owner, OrderedSet.empty).map(extended(_, Seq(slot), slot, OrderedSet(HeapTargetCondition.always)))

      case elements: HeapElements =>
        heap.references.parentsOf(elements).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) {
          case (found, collection: HeapValue) =>
            for {
              dependencies <- found
              owned <- valueDependencies(collection, OrderedSet.empty)
            } yield dependencies ++ extended(owned, Seq.empty, elements, designations(heap.references(collection), elements, isExact = false))

          case (found, _) =>
            found
        }

      case location: HeapLocation =>
        locationDependencies(location, OrderedSet(location))
    }

    private def valueDependencies(value: HeapValue, visiting: Set[HeapValue]): Option[HeapTargetDependencySet] =
      holdersOf(value).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, holder) =>
        val conditions = heap.dereference(heap.references(holder)).toTargets.conditionsOf(value)

        holder match {
          case _ if conditions.isEmpty =>
            found

          case HeapVariable(identifier) =>
            found.map(_ ++ conditions.map(HeapTargetDependency(identifier, Seq.empty, value, _)))

          case element: HeapElement if isHidden(element) =>
            None

          case slot: HeapSlot if !visiting(slot.owner) =>
            for {
              dependencies <- found
              owned <- valueDependencies(slot.owner, visiting + value)
            } yield dependencies ++ extended(owned, Seq(slot), value, conditions)

          case _ =>
            found
        }
      }

    private def locationDependencies(location: HeapLocation, visiting: Set[HeapLocation]): Option[HeapTargetDependencySet] =
      heap.references.sourcesOf(location).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, source) =>
        val conditions = designations(heap.references(source), location, isExact = true)

        source match {
          case _ if conditions.isEmpty =>
            found

          case HeapVariable(identifier) =>
            found.map(_ ++ conditions.map(HeapTargetDependency(identifier, Seq.empty, location, _)))

          case outer: HeapLocation if !visiting(outer) =>
            for {
              dependencies <- found
              designating <- locationDependencies(outer, visiting + outer)
            } yield dependencies ++ extended(designating, Seq.empty, location, conditions)

          case element: HeapElement if isHidden(element) =>
            None

          case slot: HeapSlot =>
            for {
              dependencies <- found
              owned <- valueDependencies(slot.owner, OrderedSet.empty)
            } yield dependencies ++ extended(owned.filterNot(isAmbiguous), Seq(slot), location, conditions)

          case _ =>
            found
        }
      }

    private def holdersOf(target: HeapObject): Set[HeapHolder] = {
      def holdersFrom(node: HeapObject, visited: Set[HeapObject]): Set[HeapHolder] =
        heap.references.sourcesOf(node).flatMap {
          case location: HeapLocation if visited(location) => OrderedSet.empty
          case location: HeapLocation => holdersFrom(location, visited + location)
          case holder: HeapHolder => OrderedSet(holder)
          case _ => OrderedSet.empty
        }

      holdersFrom(target, OrderedSet.empty)
    }

    private def isHidden(element: HeapElement): Boolean =
      sharersOf(element).nonEmpty

    private def sharersOf(element: HeapElement): Seq[HeapValue] =
      heap.references.parentsOf(element.parent).toSeq.collect { case value: HeapValue if value != element.owner => value }

    private def designations(reference: HeapReference, target: HeapObject, isExact: Boolean): Set[HeapTargetCondition] = reference match {
      case ExactHeapReference(`target`) =>
        OrderedSet(HeapTargetCondition.always)

      case AmbiguousHeapReference(targets) if !isExact && targets(target) =>
        OrderedSet(HeapTargetCondition.always)

      case ConditionalHeapReference(choice, thenn, elze) =>
        designations(thenn, target, isExact).map(HeapTargetCondition(Seq(choice -> true)).and(_)) ++
          designations(elze, target, isExact).map(HeapTargetCondition(Seq(choice -> false)).and(_))

      case EqualityGuardedHeapReference(_, _, thenn, elze) =>
        designations(thenn, target, isExact) ++ designations(elze, target, isExact)

      case _ =>
        OrderedSet.empty
    }

    private def extended(dependencies: HeapTargetDependencySet, slots: Seq[HeapSlot], target: HeapObject, conditions: Set[HeapTargetCondition]): HeapTargetDependencySet =
      for {
        dependency <- dependencies
        condition <- conditions
        if !dependency.condition.isDisjoint(condition)
      } yield HeapTargetDependency(dependency.variable, dependency.slots ++ slots, target, dependency.condition.and(condition))
  }

  case class HeapPointApproximation(
    scope: Int,
    
    objects: Map[HeapObject, HeapScopedObject],
    references: HeapReferences,

    results: Map[ExpressionID, HeapLocation]
  ) {
    /** The objects registered under each object: slots under their owner or element set, element sets under their collection. */
    private lazy val children: Map[HeapObject, Set[HeapObject]] =
      objects.keySet.toSeq
        .collect {
          case slot: HeapSlot => slot.parent -> (slot: HeapObject)
          case elements: HeapElements => (elements.owner: HeapObject) -> (elements: HeapObject)
        }
        .orderedGroupMap(_._1)(_._2)
        .map { case (parent, children) => parent -> children.toOrderedSet }
        .withDefaultValue(OrderedSet.empty)

    /** Every object kept alive by the variables in scope and the pending expression results. An original location keeps alive what
     * its slot is registered under: the slot is what it stands for, and must stay to be read again as the same object.
     */
    private lazy val liveObjects: Set[HeapObject] = {
      def reachFrom(visited: Set[HeapObject], heapObject: HeapObject): Set[HeapObject] = {
        if (visited(heapObject)) {
          return visited
        }

        val slotParent = heapObject match {
          case originalLocation: HeapOriginalLocation => OrderedSet(originalLocation.slot.parent)
          case _ => OrderedSet.empty[HeapObject]
        }

        (references(heapObject).toSet ++ children(heapObject) ++ slotParent).foldLeft(visited + heapObject)(reachFrom)
      }

      val roots = variables.filter(variable => objects(variable).scope <= scope) ++ results.values

      roots.foldLeft(OrderedSet.empty[HeapObject])(reachFrom)
    }

    /** The objects nothing keeps alive anymore, variables out of scope included. */
    private lazy val deadObjects: Set[HeapObject] = objects.keySet -- liveObjects

    /** Whether nothing is registered. */
    def isEmpty: Boolean = objects.isEmpty

    /** Whether `heapObject` is registered. */
    def contains(heapObject: HeapObject): Boolean = objects.contains(heapObject)

    /** The registered variables. */
    def variables: Set[HeapVariable] =
      objects.keySet.collect { case variable: HeapVariable => variable }

    /** The values `holder` resolves to. */
    def resolveValues(holder: HeapObject): Set[HeapValue] =
      references.resolve(holder).collect { case value: HeapValue => value }

    /** The elements of `collection` that the heap knows about: those registered under its element set. */
    def resolveElements(collection: HeapValue): Seq[HeapElement] =
      children(collection.elements).toSeq.collect { case element: HeapElement => element }

    /** The slots of `value` that the heap knows about: its fields, tuple components or elements. */
    def resolveSlots(value: HeapValue): Seq[HeapSlot] =
      (children(value) ++ children(value.elements)).toSeq.collect { case slot: HeapSlot => slot }

    /** Registers `heapObject` at the current scope. */
    private def withObject(heapObject: HeapObject): HeapPointApproximation = {
      if (contains(heapObject)) {
        return this
      }

      copy(objects = objects + (heapObject -> HeapScopedObject(scope, heapObject)))
    }

    /** Registers the collection of type `tpe` created at `site`, with its own element set, unless it already is: it keeps the element
     * sets it shares.
     */
    def withCollection(site: ExpressionID, tpe: Type): (HeapCollection, HeapPointApproximation) = {
      val collection = HeapCollection(site, tpe)

      (collection, withObject(collection).withElements(collection))
    }

    /** Registers the element set of `collection`, which points to it, unless it already is: an original gets one once used as a
     * collection.
     */
    def withElements(collection: HeapValue): HeapPointApproximation = {
      if (contains(collection.elements)) {
        return this
      }

      withObject(collection.elements).withReference(collection, ExactHeapReference(collection.elements))
    }

    /** Registers the location of the immutable value written at `site`: it holds no object, but is distinct for each write. */
    def withImmutableLocation(site: ExpressionID): (HeapLocation, HeapPointApproximation) = {
      val location = HeapValueLocation(site)

      (location, withLocation(location))
    }

    /** Registers the value created at `site`, of the kind given by `tpe`, unless it already is. */
    def withValue(site: ExpressionID, tpe: Type)(using Symbols): (HeapValue, HeapPointApproximation) = HeapValue(site, tpe) match {
      case _: HeapCollection => withCollection(site, tpe)
      case value => (value, withObject(value))
    }

    /** Registers `slot`, unless it already is: its owner must be registered, and gets its element set for an element. */
    private def withSlot(slot: HeapSlot): HeapPointApproximation = {
      val withParent = slot match {
        case element: HeapElement if contains(element.owner) => withElements(element.owner)
        case _ => this
      }

      if (!withParent.contains(slot.parent)) {
        throw new IllegalStateException(s"the owner of $slot is not registered")
      }

      withParent.withObject(slot)
    }

    /** Registers `location`, the location of an expression or an opaque one, unless it already is. */
    def withLocation(location: HeapLocation): HeapPointApproximation =
      withObject(location)

    /** Declares a variable pointing to `reference`. */
    def withDeclareVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation = {
      val variable = HeapVariable(identifier)

      withObject(variable)
        .withReference(variable, reference)
    }

    /** Makes a declared variable point to `reference`. */
    def withAssignVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation =
      withReference(HeapVariable(identifier), reference)

    /** Declares a variable again, at the current scope, pointing to `reference`. */
    def withReassignVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation =
      withoutObject(Seq(HeapVariable(identifier)))
        .withDeclareVariable(identifier, reference)

    /** What a variable points to. */
    def resolveVariable(identifier: Identifier): HeapReference =
      references(HeapVariable(identifier))

    /** Keeps the variables in `identifiers`, and the other variables and pending results that share an object with what is kept,
     * all at the current scope.
     */
    def withRestriction(identifiers: Set[Identifier])(using Symbols): HeapPointApproximation = {
      def reached(source: HeapObject): Set[HeapValue] = resolveObjectGraph(source).targets.values

      val (parameters, others) = variables.partition(variable => identifiers(variable.identifier))
      val candidates: Set[HeapObject] = others ++ results.values

      @tailrec
      def connected(kept: Set[HeapObject]): Set[HeapObject] = {
        val shared = kept.flatMap(reached)
        val aliases = (candidates -- kept).filter(candidate => reached(candidate).exists(shared))

        if (aliases.isEmpty) {
          return kept
        }

        connected(kept ++ aliases)
      }

      val kept = connected(parameters.toOrderedSet)
      val rescoped = kept
        .collect { case variable: HeapVariable => variable }
        .foldLeft(objects)((objects, variable) => objects.updated(variable, HeapScopedObject(scope, variable)))
        
      val keptResults = results.filter { case (_, location) => kept(location) }

      copy(objects = rescoped, results = keptResults)
        .withoutObject((candidates -- kept).collect { case variable: HeapVariable => variable })
        .finalize(scope)
    }

    /** Makes the variables `identifiers` point to nothing, keeping them declared. */
    def withoutReferencesOf(identifiers: Set[Identifier]): HeapPointApproximation =
      identifiers.foldLeft(this)((heap, identifier) => heap.withReference(HeapVariable(identifier), NoHeapReference))

    /** Makes `source`, which is registered, point to `reference`, whose original locations must be registered. */
    def withReference(source: HeapObject, reference: HeapReference): HeapPointApproximation = {
      if (!contains(source)) {
        throw new IllegalStateException(s"$source is updated but not registered")
      }

      reference.toSet
        .collectFirst { case location: HeapOriginalLocation if !contains(location) => location }
        .foreach(location => throw new IllegalStateException(s"$source is updated to $location, which is not registered"))

      copy(references = references.updated(source, reference))
    }

    /** Registers the original locations `reference` points to that are not yet, each pointing to the original of its slot, first seen
     * at `site`; a slot of immutable type holds no object, and its original location points to nothing.
     *
     * An element still holding its original, when it is registered, holds it only if its index differs from those of the other
     * elements the heap knows, which may be the same element: otherwise it holds what that element holds now. Those elements must
     * point only to registered locations. The original location itself holds the original only, as the guard is met through the
     * element.
     *
     * {{{
     *   o[m1] --> l1,  o[m2] --> l2,  first read of o[k]    ==>    o[k] --> {k != m1 ? {k != m2 ? @original(o[k]) : l2} : l1},
     *                                                               @original(o[k]) --> original(o[k])
     * }}}
     */
    def withOriginal(site: ExpressionID, reference: HeapReference)(using Symbols): HeapPointApproximation =
      reference.toSet.foldLeft(this) {
        case (heap, location @ HeapOriginalLocation(slot)) if !heap.contains(location) && slot.isImmutable =>
          heap.withObject(location)

        case (heap, location @ HeapOriginalLocation(slot)) if !heap.contains(location) =>
          val original = HeapOriginalValue(slot)(site)
          val registered = heap.withObject(location).withObject(original).withReference(location, ExactHeapReference(original))

          slot match {
            case element: HeapElement if heap.contains(element) && heap.references.get(element).isEmpty =>
              val twins = heap.resolveTwins(element)

              twins.foreach { twin =>
                heap.references(twin).toSet
                  .collectFirst { case target if !heap.contains(target) => target }
                  .foreach(target => throw new IllegalStateException(s"$twin points to $target, which is not registered"))
              }

              val content = twins.foldRight(ExactHeapReference(location): HeapReference) { (twin, inner) =>
                HeapReference.guarded(element.index, twin.index, inner, heap.references(twin))
              }

              registered.withReference(element, content)

            case _ =>
              registered
          }

        case (heap, _) => heap
      }

    /** Registers `slot`, unless it already is, with the original locations it points to, first seen at `site` (see `withSlot` and
     * `withOriginal`).
     */
    def withRegisteredSlot(site: ExpressionID, slot: HeapSlot)(using Symbols): HeapPointApproximation = {
      val slotted = withSlot(slot)

      slotted.withOriginal(site, slotted.references(slot))
    }

    /** Makes `slot` point to `reference`, registering the originals it points to as first seen at `site`. Writing an element of mutable
     * type, the other elements of its collection the heap knows, which may be the same element, keep what they held only if their index
     * differs, and hold `reference` otherwise. An element of immutable type holds no object: its twins add `reference` to what they hold,
     * unguarded.
     *
     * {{{
     *   o[m] --> l,  writing o[k] := w    ==>    o[k] --> w,  o[m] --> {k != m ? l : w}
     * }}}
     */
    def withSlotContent(site: ExpressionID, slot: HeapSlot, reference: HeapReference)(using Symbols): HeapPointApproximation = {
      val registered = withSlot(slot)

      slot match {
        case element: HeapElement if !element.isImmutable =>
          val twins = registered.resolveTwins(element)
          val held = twins.foldLeft(this)((heap, twin) => heap.withRegisteredSlot(site, twin)).withOriginal(site, reference)
          val written = held.withSlot(slot).withReference(slot, reference)

          twins.foldLeft(written) { (heap, twin) =>
            heap.withReference(twin, HeapReference.guarded(element.index, twin.index, heap.references(twin), reference))
          }

        case element: HeapElement =>
          val written = registered.withOriginal(site, reference).withReference(slot, reference)

          registered.resolveTwins(element).foldLeft(written)((heap, twin) => heap.withReference(twin, heap.references(twin).union(reference)))

        case _ =>
          registered.withOriginal(site, reference).withReference(slot, reference)
      }
    }

    private def resolveTwins(element: HeapElement): Seq[HeapElement] =
      resolveElements(element.owner).filter(_ != element)

    /** Registers the original locations that some reference points to, as joining heaps at `site` makes the defaults of one explicit. */
    private def withOriginalTargets(site: ExpressionID)(using Symbols): HeapPointApproximation =
      references.sources.foldLeft(this)((heap, source) => heap.withOriginal(site, heap.references(source)))

    /** Unregisters `heapObjects` and drops their references. */
    def withoutObject(heapObjects: Iterable[HeapObject]): HeapPointApproximation = {
      val removed = heapObjects.toOrderedSet

      copy(objects = objects -- removed, references = references.prune(removed))
    }

    /** Records `reference` as the result of `target`: the location it is, or a new location pointing to it. */
    def withExpressionResult(target: Expr, reference: HeapReference): HeapPointApproximation = {
      val site = ExpressionID(target)

      reference match {
        case ExactHeapReference(location: HeapLocation) =>
          copy(results = results + (site -> location))

        case _ =>
          val location = HeapValueLocation(site)

          withLocation(location)
            .withReference(location, reference)
            .copy(results = results + (site -> location))
      }
    }

    /** The reference to the location of the result recorded at `site`, or to nothing when none is. */
    def resolveResult(site: ExpressionID): HeapReference =
      results
        .get(site)
        .fold(NoHeapReference: HeapReference)(ExactHeapReference(_))

    /** Forgets the results recorded at `sites`. */
    def withoutResults(sites: Set[ExpressionID]): HeapPointApproximation =
      copy(results = results -- sites)

    /** Forgets the results recorded for `e` and its subexpressions. */
    def withoutResults(e: Expr): HeapPointApproximation =
      withoutResults(exprOps.collect[ExpressionID](inner => OrderedSet(ExpressionID(inner)))(e))

    /** The same heap, at `scope`. */
    def withScope(scope: Int): HeapPointApproximation =
      copy(scope = scope)

    /** The heap at `scope` in canonical form, without what nothing keeps alive: see `normalize` and `prune`. */
    def finalize(scope: Int)(using Symbols): HeapPointApproximation =
      normalize.prune(scope)

    /** The heap in canonical form: each object that may point to several targets points to a single one when it can, until none
     * can, as resolving one object can make another resolvable.
     *
     * A collection gets back its own element set only, when it is the only collection still pointing to the element sets of others
     * it points to, and each of their elements is either hidden by an element of its own at the same index, or closed.
     *
     * Any other object points to the intersection of what some of its targets hold (see `HeapObjectGraph.intersect`) instead of
     * them: those that are trees, so that what they share can be told slot by slot, and that nothing but the object reaches into.
     * Each choice of a conditional reference is normalized on its own: the targets the other choices still point to keep what they
     * reach, and none of them is the one the intersection is built from, as building it rewrites that target. What a guard points to
     * is left as is: a guard is never resolved.
     *
     * The intersection is built from the target created the fewest loop iterations back, which it keeps. Keeping an older one would
     * move it one more iteration back at each pass over a loop that contains the choice, as when a call in the loop may or may not
     * replace an object, until the loop head reaches it at two levels and collapses it (see `collapseIterations`).
     */
    @tailrec
    private def normalize(using symbols: Symbols): HeapPointApproximation = {
      def normalizeCollection(heap: HeapPointApproximation, collection: HeapValue): HeapPointApproximation = {
        val collectionElements = collection.elements
        val collectionAccessors = heap.resolveElements(collection).map(_.accessor).toOrderedSet
        val collectionExternalElements = heap.references(collection).toSet.collect {
          case elements: HeapElements if elements != collectionElements => elements
        }

        def isDisposable(element: HeapElement): Boolean = {
          val below = heap.resolveObjectGraph(element)

          collectionAccessors(element.accessor) || (heap.isClosed(below) && !below.isOpaque)
        }

        val forgottenElements = collectionExternalElements
          .filter(elements => heap.references.parentsOf(elements).size == 1)
          .filter(elements => heap.resolveElements(elements.owner).forall(isDisposable))

        if (forgottenElements.isEmpty) {
          return heap
        }

        heap.withoutObject(forgottenElements ++ forgottenElements.flatMap(elements => heap.resolveElements(elements.owner)))
      }

      def containsAmbiguity(reference: HeapReference): Boolean = reference match {
        case _: AmbiguousHeapReference => true
        case ConditionalHeapReference(_, thenn, elze) => containsAmbiguity(thenn) || containsAmbiguity(elze)
        case _ => false
      }

      /** The number of loop iterations back that `target` was created, as its site tells. */
      def iterationsBack(target: HeapObject): Int = target match {
        case HeapValueLocation(site) => site.contexts.count(_.isIteration)
        case _ => 0
      }

      def normalizeTargets(heap: HeapPointApproximation, targets: Set[HeapObject], kept: Set[HeapObject]): (HeapPointApproximation, HeapReference) = {
        val unchanged = (heap, HeapReference.union(targets.map(ExactHeapReference(_))))
        val alternatives = targets
          .map(heap.resolveObjectGraph)
          .filter(target => target.isTree && heap.isClosed(target))
          .toSeq
          .sortBy(target => (kept(target.root), target.root.isInstanceOf[HeapOriginalLocation], iterationsBack(target.root)))

        if (alternatives.isEmpty || kept(alternatives.head.root)) {
          return unchanged
        }

        val intersection = alternatives.reduce(_.intersect(_))
        val keptObjects = kept.flatMap(target => heap.resolveObjectGraph(target).objects)
        val deadObjects = alternatives.flatMap(_.objects).toOrderedSet -- intersection.objects -- keptObjects

        val prunedHeap = heap.withoutObject(deadObjects)
        val registered = intersection.objects.foldLeft(prunedHeap)((heap, o) => heap.withObject(o))
        val withIntersection = intersection.references.sources
          .foldLeft(registered)((heap, source) => heap.withReference(source, intersection.references(source)))

        (withIntersection, HeapReference.union((targets -- alternatives.map(_.root) + intersection.root).map(ExactHeapReference(_))))
      }

      def normalizeReference(heap: HeapPointApproximation, reference: HeapReference, kept: Set[HeapObject]): (HeapPointApproximation, HeapReference) = reference match {
        case AmbiguousHeapReference(targets) =>
          normalizeTargets(heap, targets, kept)

        case ConditionalHeapReference(condition, thenn, elze) =>
          val (thenHeap, normalizedThenn) = normalizeReference(heap, thenn, kept ++ elze.toSet)
          val (elzeHeap, normalizedElze) = normalizeReference(thenHeap, elze, kept ++ normalizedThenn.toSet)

          (elzeHeap, HeapReference.conditional(condition, normalizedThenn, normalizedElze))

        case other =>
          (heap, other)
      }

      def normalizeValue(heap: HeapPointApproximation, holder: HeapObject): HeapPointApproximation = {
        val reference = heap.references(holder)
        val (normalizedHeap, normalizedReference) = normalizeReference(heap, reference, OrderedSet.empty)

        if (normalizedReference == reference) {
          return heap
        }

        normalizedHeap.withReference(holder, normalizedReference)
      }

      val normalized = references.sources.foldLeft(this) { (heap, holder) =>
        (holder, heap.references(holder)) match {
          case _ if holder.isOpaque => heap
          case (collection: HeapValue, _: AmbiguousHeapReference) => normalizeCollection(heap, collection)
          case (_: HeapValue, _) => heap
          case (_, reference) if containsAmbiguity(reference) => normalizeValue(heap, holder)
          case _ => heap
        }
      }

      if (normalized == this) {
        return this
      }

      normalized.normalize
    }

    /** Whether `graph` is reached only through its root, which a single object holds: nothing else reaches below the root, no pending
     * result points into the graph, and the root is not reached back through a cycle. The sources in `ignored` do not count.
     */
    private def isClosed(graph: HeapObjectGraph, ignored: Iterable[HeapObject] = Seq.empty): Boolean = {
      def sourcesOf(node: HeapObject): Set[HeapObject] = references.sourcesOf(node) -- ignored

      val root = graph.root
      val region = graph.objects - root
      val rootSources = sourcesOf(root)

      def isBelow(source: HeapObject): Boolean = source match {
        case slot: HeapSlot => region(slot.owner)
        case _ => region(source)
      }

      val isReentered = rootSources.exists(isBelow) || (root match {
        case slot: HeapSlot => region(slot.owner)
        case _ => false
      })

      rootSources.size <= 1 &&
        !isReentered &&
        !results.valuesIterator.exists(graph.objects) &&
        region.forall(node => sourcesOf(node).forall(source => source == root || isBelow(source)))
    }

    /** The heap at `scope`, without what nothing keeps alive.
     *
     * The variables that go out of scope are dead. Removing the dead objects once leaves none, as nothing a live object points to is
     * dead.
     *
     * The elements whose index depends on a variable gone out of scope are dangling. Those that are forgettable together (see
     * `isForgettable`) are removed, with what only they kept alive; the others stay, as their index still denotes the same element,
     * and only a rewrite that must name it is rejected. The conditions and guards on a variable gone out of scope stay: the variable
     * still stands for the one value it had, and one condition or atom may decide several references together (`l -> {c ? orig@r :
     * orig@l}`, `r -> {c ? orig@l : orig@r}` keeps `l` and `r` disjoint). The refreshes and the assertions read both sides (see
     * `HeapApproximationAnalysis.resolveRefreshes`).
     */
    def prune(scope: Int)(using Symbols): HeapPointApproximation = {
      val scoped = withScope(scope)
      val outOfScope = scoped.deadObjects.collect { case HeapVariable(identifier) => identifier }
      val alive = scoped.withoutObject(scoped.deadObjects)

      if (outOfScope.isEmpty) {
        return alive
      }

      @tailrec
      def forgettable(candidates: Set[HeapElement]): Set[HeapElement] = {
        val kept = candidates.filter(alive.isForgettable(_, candidates))

        if (kept == candidates) {
          return candidates
        }

        forgettable(kept)
      }

      val dangling = alive.objects.keySet.collect { case element: HeapElement if element.hasDependencyOn(outOfScope) => element }
      val forgotten = forgettable(dangling)
      val kept = alive.withoutObject(forgotten)

      kept.withoutObject(kept.deadObjects)
    }

    /** Whether forgetting `element`, with the other elements of `dangling`, loses no sharing: in no consistent case (see
     * `HeapReference.isConsistent`) does a live binding outside its collection reach an object that `element` reaches. The bindings are
     * the variables, the pending results, and, from them, the slots of what they reach; an element of the same collection counts only
     * where it is another element, its index differing from that of `element`, as otherwise both are one element. For the same reason,
     * what `element` reaches is only judged where it is another element than those of its collection that stay. The atoms of the
     * guards met on the way are conjoined.
     */
    private def isForgettable(element: HeapElement, dangling: Set[HeapElement]): Boolean = {
      def designated(reference: HeapReference, atoms: Seq[(Expr, Expr, Boolean)]): Seq[(HeapObject, Seq[(Expr, Expr, Boolean)])] =
        references.dereference(reference, atoms).cases.map((target, guards) => target -> (atoms ++ guards))

      def heldBy(target: HeapObject, atoms: Seq[(Expr, Expr, Boolean)]): Seq[(HeapObject, Seq[(Expr, Expr, Boolean)])] = target match {
        case value: HeapValue =>
          val elements = (children(value) ++ references(value).toSet).collect { case elements: HeapElements => elements }
          val slots = (children(value) ++ elements.flatMap(children)).toSeq.collect { case slot: HeapSlot if slot.parent != element.parent => slot }

          slots.flatMap(slot => designated(references(slot), atoms))

        case opaque: HeapOpaqueLocation =>
          designated(references(opaque), atoms)

        case _ =>
          Seq.empty
      }

      @tailrec
      def reach(pending: List[(HeapObject, Seq[(Expr, Expr, Boolean)])], reached: Seq[(HeapObject, Seq[(Expr, Expr, Boolean)])]): Seq[(HeapObject, Seq[(Expr, Expr, Boolean)])] = pending match {
        case Nil =>
          reached

        case (target, atoms) :: rest if reached.exists { case (other, otherAtoms) => other == target && otherAtoms.forall(atoms.contains) } =>
          reach(rest, reached)

        case (target, atoms) :: rest =>
          reach(heldBy(target, atoms).toList ++ rest, reached :+ (target -> atoms))
      }

      val roots = variables.toSeq.map(variable => references(variable) -> Seq.empty[(Expr, Expr, Boolean)]) ++
        results.values.toSeq.map(location => (ExactHeapReference(location): HeapReference) -> Seq.empty[(Expr, Expr, Boolean)]) ++
        resolveTwins(element).map(twin => references(twin) -> Seq((element.index, twin.index, true)))

      val staying = resolveTwins(element).filterNot(dangling).map(twin => (element.index, twin.index, true))
      val inner = reach(designated(references(element), staying).toList, Seq.empty)
      val outer = reach(roots.toList.flatMap { case (reference, atoms) => designated(reference, atoms) }, Seq.empty)

      !outer.exists { case (target, atoms) =>
        inner.exists { case (held, heldAtoms) => held == target && HeapReference.isConsistent(atoms ++ heldAtoms) }
      }
    }

    /** Replaces objects as given by `substitution`, merging those that become equal. */
    def renamed(substitution: PartialFunction[HeapObject, HeapObject]): HeapPointApproximation = {
      val newObjects = objects.foldLeft(OrderedMap.empty[HeapObject, HeapScopedObject]) { case (objects, (heapObject, scoped)) =>
        val key = heapObject.substitute(substitution)

        objects.updatedWith(key) {
          case Some(existing) => Some(existing.copy(scope = existing.scope.min(scoped.scope)))
          case None => Some(HeapScopedObject(scoped.scope, key))
        }
      }

      val newResults = results.map { case (site, location) => site -> location.substitute(substitution) }

      copy(objects = newObjects, references = references.substitute(substitution), results = newResults)
    }

    /** Moves `heapObjects` under `registry`, all at once. */
    def withRelocate(registry: ExpressionRegistry, heapObjects: Iterable[HeapObject]): HeapPointApproximation =
      renamed(heapObjects.map(heapObject => heapObject -> heapObject.relocate(registry)).toOrderedMap)

    /** Translates indices, conditions and the atoms of guards through `substitution`, replacing each of its keys by its value: from a
     * callee's parameters to the arguments of its call, from an index to another one it is equal to, or from a variable of a loop body
     * to the one standing for its previous iterations. The index of an element is translated wherever the element appears, also as the
     * slot of an original. Two elements whose indices become equal become one, holding what both held; a guard whose two indices
     * become equal is resolved.
     */
    def withSubstitution(substitution: Map[Expr, Expr]): HeapPointApproximation = {
      def reindexed: PartialFunction[HeapObject, HeapObject] = {
        case HeapElement(owner, ElementAccessor(index)) if exprOps.exists(substitution.contains)(index) =>
          owner.substitute(reindexed) match {
            case reindexedOwner: HeapValue => HeapElement(reindexedOwner, ElementAccessor(exprOps.replace(substitution, index)))
            case other => throw new IllegalArgumentException(s"Substitution maps owner $owner to non-value $other")
          }
      }

      copy(references = references.map(_.withSubstitution(substitution))).renamed(reindexed)
    }

    /** Forgets the conditions that mention one of `identifiers` (see `HeapReference.withoutConditionOn`), keeping the targets of both
     * sides.
     */
    def withoutConditionOn(identifiers: Set[Identifier]): HeapPointApproximation =
      copy(references = references.map(_.withoutConditionOn(identifiers)))

    /** Forgets the guards that mention one of `identifiers` (see `HeapReference.withoutGuardOn`), keeping the targets of both sides. */
    def withoutGuardOn(identifiers: Set[Identifier]): HeapPointApproximation =
      copy(references = references.map(_.withoutGuardOn(identifiers)))

    /** The values and the locations of expressions that did not exist in `before`. */
    def created(before: HeapPointApproximation): Set[HeapObject] =
      objects.keySet.collect {
        case value @ (_: HeapInstance | _: HeapTuple | _: HeapCollection) if !before.contains(value) => value
        case location: HeapValueLocation if !before.contains(location) => location
      }

    /** The elements of mutable type that hold something else than in `before`, whatever the guards, apart from those that only
     * registered their original.
     */
    def resolveReplacedElements(before: HeapPointApproximation)(using Symbols): Seq[HeapElement] = {
      def holdsOriginal(element: HeapElement): Boolean =
        resolveValues(element).forall {
          case original: HeapOriginalValue => original.slot == element
          case _ => false
        }

      def isReplaced(element: HeapElement): Boolean =
        before.references(element).withDistinctIndices != references(element).withDistinctIndices

      objects.keySet.toSeq.collect {
        case element: HeapElement if !element.isImmutable && isReplaced(element) && !holdsOriginal(element) =>
          element
      }
    }

    /** Imports the slots `other` assigned, the locations it created and the originals it registered. */
    def withOverride(other: HeapPointApproximation): HeapPointApproximation = {
      val sources = other.references.sources.filter {
        case _: HeapSlot => true
        case location: HeapValueLocation => !contains(location)
        case location: HeapOriginalLocation => !contains(location)
        case _ => false
      }
      val imported = copy(objects = (other.objects -- other.variables) ++ objects)

      sources.foldLeft(imported)((heap, source) => heap.withReference(source, other.references(source)))
    }

    /** The union of both heaps, joined at `expr`: objects, references and results. */
    def merge(expr: Expr, other: HeapPointApproximation)(using Symbols): HeapPointApproximation =
      join(expr, other, OrderedSet.empty)(_.union(_))

    /** Registers the elements `other` knows and this heap does not, of the collections it knows, with their originals first seen at
     * `site` (see `withOriginal`), then adopts the references `other` has for the other objects this heap does not know.
     */
    private def withForeignReferences(site: ExpressionID, other: HeapPointApproximation)(using Symbols): HeapPointApproximation = {
      val registered = other.objects.keySet.foldLeft(this) {
        case (heap, element: HeapElement) if heap.contains(element.owner) && !heap.contains(element) =>
          heap.withRegisteredSlot(site, element)

        case (heap, _) => heap
      }

      val adopted = other.references.sources.foldLeft(registered.references) {
        case (result, slot: HeapSlot) if !registered.contains(slot.owner) && result.get(slot).isEmpty => result.updated(slot, other.references(slot))
        case (result, value: HeapValue) if !registered.contains(value) => result.updated(value, other.references(value))
        case (result, location: HeapOriginalLocation) if !registered.contains(location) => result.updated(location, other.references(location))
        case (result, _) => result
      }

      registered.copy(references = adopted)
    }

    /** Joins at `expr` the heaps of the two branches of an `if` on `condition`: registries and results are merged, references that
     * differ become conditional on `condition`.
     */
    def mergeWithCondition(expr: Expr, condition: Expr, elze: HeapPointApproximation)(using Symbols): HeapPointApproximation =
      join(expr, elze, exprOps.variablesOf(condition))(_.conditional(condition, _))

    private def join(expr: Expr, other: HeapPointApproximation, variables: Set[Variable])(combine: (HeapReferences, HeapReferences) => HeapReferences)(using Symbols): HeapPointApproximation = {
      if (isEmpty) {
        return other
      }

      if (other.isEmpty) {
        return this
      }

      val site = ExpressionID(expr)
      val joined = withForeignReferences(site, other)
      val otherJoined = other.withForeignReferences(site, this)

      val registered = variables.foldLeft(copy(objects = otherJoined.objects ++ joined.objects))((heap, variable) => heap.withObject(HeapVariable(variable.id)))
      val merged = registered.copy(
        references = combine(joined.references, otherJoined.references),
        results = results ++ other.results
      )

      merged.withOriginalTargets(site)
    }

    /** `reference` with every location replaced by what it points to, except the opaque locations (see `HeapReferences.dereference`). */
    def dereference(reference: HeapReference): HeapReference =
      references.dereference(reference)

    /** The heap with each guard whose atom is in `atoms`, which the program asserted, replaced by its `thenn`. */
    def withDischarged(atoms: Set[(Expr, Expr)]): HeapPointApproximation =
      copy(references = references.map(_.withDischarged(atoms)))

    /** The atoms of the guards of all references, as their two indices. */
    def atoms: Set[(Expr, Expr)] =
      references.sources.toSeq.flatMap(source => references(source).atoms).toOrderedSet

    /** The heap with every guard replaced by its `thenn`, as where the indices of all guards differ. */
    def withDistinctIndices: HeapPointApproximation =
      withDischarged(atoms)

    /** The part of this heap that `root` reaches: the registered objects reached from it through references and slots, and their references. */
    def resolveObjectGraph(root: HeapObject): HeapObjectGraph = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ references(node).toSet ++ children(node), reached + node)
      }

      val objects = reach(List(root), OrderedSet.empty).filter(node => node == root || contains(node))
      val treeReferences = objects.foldLeft(HeapReferences.empty) { (result, source) =>
        references.get(source).fold(result)(result.updated(source, _))
      }

      HeapObjectGraph(root, objects, treeReferences)
    }

    /** The part of this heap above `graph`: the paths from the variables to each of its objects. */
    def resolveDependencyGraph(graph: HeapObjectGraph): HeapObjectDependencyGraph =
      new HeapObjectDependencyGraph(this, graph)

    /** The paths from the variables to what `source` points to and to each value inside it, under the conditions both hold. Throws as
     * `HeapObjectDependencyGraph.dependencies` does.
     */
    private def resolvePathsTo(source: HeapObject): Seq[HeapTargetDependency] = {
      val graph = resolveObjectGraph(source)

      resolveDependencyGraph(graph).dependenciesOn(graph.targets)
    }

    /** Whether every variable path reaching what `source` points to goes through `source`, none of it being hidden behind an opaque location. */
    def isFresh(source: HeapObject): Boolean = {
      if (resolveObjectGraph(source).isOpaque) {
        return false
      }

      try {
        resolvePathsTo(source).forall(_.isReachable(source))
      } catch {
        case _: HeapError => false
      }
    }
  }

  object HeapPointApproximation {
    /** The union of `heaps`, joined at `expr`, or the empty heap at `scope` when there are none. */
    def merge(expr: Expr, scope: Int, heaps: Seq[HeapPointApproximation])(using Symbols): HeapPointApproximation =
      heaps.reduceOption(_.merge(expr, _)).getOrElse(empty(scope))

    /** The heap with nothing registered, at `scope`. */
    def empty(scope: Int): HeapPointApproximation = HeapPointApproximation(scope, OrderedMap.empty, HeapReferences.empty, OrderedMap.empty)

    /** The heap at the entry of a function: each mutable parameter points to a location holding its own original value. */
    def initial(scope: Int, params: Seq[ValDef])(using symbols: Symbols): HeapPointApproximation = {
      def declareParameter(heap: HeapPointApproximation, vd: ValDef): HeapPointApproximation = {
        if (!symbols.isMutableType(vd.tpe)) {
          return heap.withDeclareVariable(vd.id, NoHeapReference)
        }

        val site = ExpressionID(vd.toVariable)
        val location = HeapValueLocation(site)
        val (value, registered) = heap.withValue(site, vd.tpe)

        registered
          .withLocation(location)
          .withReference(location, ExactHeapReference(value))
          .withDeclareVariable(vd.id, ExactHeapReference(location))
      }

      params.foldLeft(empty(scope))(declareParameter)
    }
  }
}
