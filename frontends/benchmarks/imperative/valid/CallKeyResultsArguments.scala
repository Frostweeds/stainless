import stainless.lang._

object CallKeyResultsArguments {
  case class Box(var v: Int)

  def g(a: Array[Box], k: Int): Box = {
    require(0 <= k && k < a.length)
    a(k)
  }

  def h(x: Box, y: Box): Unit = {
    x.v = 1
    y.v = 2
    assert(x.v == 1)
  }

  def f(a: Array[Box], k1: Int, k2: Int): Unit = {
    require(0 <= k1 && k1 < a.length && 0 <= k2 && k2 < a.length && k1 != k2)
    val r1 = g(a, k1)
    val r2 = g(a, k2)
    h(r1, r2)
    assert(a(k1).v == 1 && a(k2).v == 2)
  }
}
