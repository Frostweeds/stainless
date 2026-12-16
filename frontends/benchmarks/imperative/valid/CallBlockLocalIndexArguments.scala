import stainless.lang._

object CallBlockLocalIndexArguments {
  case class Box(var v: Int)

  def g(x: Box, y: Box): Unit = {
    x.v = 1
    y.v = 2
    assert(x.v == 1)
  }

  def f(a: Array[Box], i: Int, n: Int): Unit = {
    require(0 <= i && i < a.length && 0 <= n && n < a.length && i != n)
    {
      val j = n
      g(a(i), a(j))
    }
    assert(a(i).v == 1 && a(n).v == 2)
  }
}
