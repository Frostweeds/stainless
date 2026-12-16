import stainless.lang._

object CallTwiceLocalKey {
  case class Box(var v: Int)

  def g(a: Array[Box], k: Int): Unit = {
    require(0 <= k && k < a.length)
    val j = k
    val y = a(j)
    y.v = 1
  }

  def f(a: Array[Box], k1: Int, k2: Int): Unit = {
    require(0 < k1 && k1 < a.length && 0 < k2 && k2 < a.length)
    val x = a(0)
    x.v = 0
    g(a, k1)
    g(a, k2)
    assert(x.v == 0 && a(k1).v == 1 && a(k2).v == 1)
  }
}
