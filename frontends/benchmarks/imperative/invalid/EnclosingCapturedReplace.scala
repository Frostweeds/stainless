import stainless.lang._

object EnclosingCapturedReplace {
  case class Box(var v: Int)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(0 <= i && i < a.length && 0 <= j && j < a.length)

    def h(): Unit = {
      require(0 <= i && i < a.length)
      a(i).v = 1
    }

    def g(): Unit = {
      require(0 <= i && i < a.length && 0 <= j && j < a.length)

      def k(): Unit = {
        require(0 <= i && i < a.length && 0 <= j && j < a.length)
        val x = a(j)
        x.v = 0
        a(i) = Box(5)
        h()
        assert(x.v == 1 || i != j)
      }

      k()
    }

    g()
  }
}
