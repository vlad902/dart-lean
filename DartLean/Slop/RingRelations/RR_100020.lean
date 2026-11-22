module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Slop.Rings.R_97.Def

@[expose] public section

namespace DartLean

/-- `RING_000069` (`ℤ_(2)`) `CORNER_OF` `RING_000097` (Puninski's triangular ring `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`), using the idempotent `e₁₁`: the corner is the top-left entry (`Triangular.cornerOf_A`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100020 : CornerOf R_69 R_97 :=
  Triangular.cornerOf_A

end DartLean
