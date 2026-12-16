import stainless.lang._

object LocalFunctionVarIndex {
  case class Box(var v: Int)

  def f(a: Array[Box], k: Int, n: Int): Unit = {
    require(0 <= k && k < a.length && 0 <= n && n < a.length && n != k)

    def h(j: Int): Box = {
      require(0 <= j && j < a.length)
      a(j)
    }

    var i = n
    val x = a(k)
    x.v = 0
    val r = h(i)
    i = k
    r.v = 5
    assert(x.v == 0 && a(n).v == 5)
  }
}
