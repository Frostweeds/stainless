import stainless.lang._

object LocalFunctionCapturedWriteArgument {
  case class Box(var v: Int)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(0 <= i && i < a.length && 0 <= j && j < a.length)

    def h(): Unit = {
      require(0 <= i && i < a.length)
      a(i).v = 1
    }

    def g(x: Box): Unit = {
      require(0 <= i && i < a.length)
      x.v = 0
      h()
      assert(x.v == 0)
    }

    g(a(j))
  }
}
