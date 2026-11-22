module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_198.Def
public import DartLean.Slop.Rings.R_5.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000186`: `RING_000198` (`ℍ[X]`) `POLYNOMIAL_RING_OF` `RING_000005` (`ℍ`).
`R_198 := Polynomial (Quaternion ℝ)` and `R_5 := Quaternion ℝ` are definitionally the same as
`Polynomial R_5`. -/
@[dart_ring_rel]
theorem RR_186 : PolynomialRingOf R_198 R_5 :=
  ⟨RingEquiv.refl (Polynomial (Quaternion ℝ))⟩

end DartLean
