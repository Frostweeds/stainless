import stainless.lang._

object LocalFunctionCapturedWrite {
  case class Box(var v: Int)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(0 <= i && i < a.length && 0 <= j && j < a.length && i != j)

    def h(): Unit = {
      require(0 <= i && i < a.length)
      a(i).v = 1
    }

    def g(): Unit = {
      require(0 <= i && i < a.length && 0 <= j && j < a.length && i != j)
      val x = a(j)
      x.v = 0
      h()
      assert(x.v == 0 && a(i).v == 1)
    }

    g()
  }
}
