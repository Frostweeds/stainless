import stainless.lang._

object LocalFunctionIndexAfterCall {
  case class Box(var v: Int)

  def f(a: Array[Box], k: Int, n: Int): Unit = {
    require(0 <= k && k < a.length && 0 <= n && n < a.length)

    def h(j: Int): Unit = {
      require(0 <= j && j < a.length)
      a(j).v = 1
    }

    val x = a(k)
    x.v = 0
    h(n)
    x.v = 5
    assert(a(k).v == 5 && (n == k || a(n).v == 1))
  }
}
