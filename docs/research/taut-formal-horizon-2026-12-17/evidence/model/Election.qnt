// Independent, hand-written Quint interpretation of std11's six enabled events.
// The switches use the same two guards as the original and control Taut inputs.
module Election {
  var s: {v0: int, v1: int, v2: int, l0: bool, l1: bool}
  action init = s' = {v0: 0, v1: 0, v2: 0, l0: false, l1: false}
  def votes(c: int): int =
    (if (s.v0 == c) 1 else 0) + (if (s.v1 == c) 1 else 0) + (if (s.v2 == c) 1 else 0)
  action advance(guard: int): bool = any {
    all {s.v0 == 0, s' = s.with("v0", 1)},
    all {s.v1 == 0, s' = s.with("v1", 1)},
    all {s.v1 == guard, s' = s.with("v1", 2)},
    all {s.v2 == 0, s' = s.with("v2", 2)},
    all {not(s.l0), votes(1) >= 2, s' = s.with("l0", true)},
    all {not(s.l1), votes(2) >= 2, s' = s.with("l1", true)},
    s' = s,
  }
  action original = advance(1)
  action control = advance(0)
  val safety_inv = not(s.l0 and s.l1)
}
