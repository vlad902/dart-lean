module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_19.Def

@[expose] public section

namespace DartLean

/-- `RING_000001` (`ℤ`) `CORNER_OF` `RING_000019` (the triangular ring `[[ℤ, ℚ], [0, ℚ]]`), using the idempotent `e₁₁`: the corner is the top-left entry (`Triangular.cornerOf_A`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100019 : CornerOf R_1 R_19 :=
  ⟨Triangular.e, Triangular.isIdempotentElem_e, ⟨(Triangular.cornerEquivA (A := ℤ) (B := ℚ) (N := R_19N) : ℤ ≃+* _)⟩⟩

end DartLean
