import stainless.lang._

object NestedCapturedRead {
  case class Box(var v: Int)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(0 <= i && i < a.length && 0 <= j && j < a.length)

    def h(): Int = {
      require(0 <= i && i < a.length)
      a(i).v
    }

    def g(): Unit = {
      require(0 <= i && i < a.length && 0 <= j && j < a.length)
      val x = a(j)
      x.v = 0
      a(i) = Box(5)
      val r = h()
      assert(r == 5)
      assert(x.v == 0)
    }

    g()
  }
}
