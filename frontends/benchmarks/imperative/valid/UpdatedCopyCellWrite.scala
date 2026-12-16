import stainless.lang._

object UpdatedCopyCellWrite {
  case class Box(var v: Int)

  def f(k: Int): Unit = {
    require(0 < k && k < 3)
    val a = Array(Box(1), Box(2), Box(3))
    val b = a.updated(0, Box(0))
    b(k).v = 7
    assert(b(0).v == 0 && b(k).v == 7)
  }
}
