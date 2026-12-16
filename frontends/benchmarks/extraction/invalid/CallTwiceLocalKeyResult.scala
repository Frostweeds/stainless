import stainless.lang._

object CallTwiceLocalKeyResult {
  case class Box(var v: Int)

  def g(a: Array[Box], k: Int): Box = {
    require(0 <= k && k < a.length)
    val j = k
    a(j)
  }

  def f(a: Array[Box], k1: Int, k2: Int): Unit = {
    require(0 <= k1 && k1 < a.length && 0 <= k2 && k2 < a.length)
    val r1 = g(a, k1)
    val r2 = g(a, k2)
    r2.v = 0
    r1.v = 5
    assert(r2.v == 0)
  }
}
