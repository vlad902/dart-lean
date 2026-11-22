module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_170.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000021`: `RING_000170` (basic ring of Nakayama's QF ring) `CORNER_OF`
`RING_000072` (Nakayama's quasi-Frobenius ring that isn't Frobenius), forgetting fullness of
`RR_20`. -/
@[dart_ring_rel]
theorem RR_21 : CornerOf R_170 R_72 :=
  ⟨e_72, e_72_isIdempotentElem, ⟨RingEquiv.refl _⟩⟩

end DartLean
