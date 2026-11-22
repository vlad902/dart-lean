module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Slop.Rings.R_46.Def

@[expose] public section

namespace DartLean

/-- `RING_000069` (`ℤ_(2)`) `CORNER_OF` `RING_000046` (the triangular ring `[[𝔽₂, 𝔽₂], [0, ℤ_(2)]]`), using the idempotent `e₂₂`: the corner is the bottom-right entry (`Triangular.cornerOf_B`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100018 : CornerOf R_69 R_46 :=
  Triangular.cornerOf_B

end DartLean
