module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_119.Krull
public import DartLean.Slop.Rings.R_175.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000084`: `RING_000175` (`ℚ[x,x⁻¹]`) `IMAGE_OF` `RING_000119` (the
Toeplitz–Jacobson algebra). The surjection `R_119Krull.lhom : x ↦ T, y ↦ T⁻¹`. -/
@[dart_ring_rel]
theorem RR_84 : ImageOf R_175 R_119 :=
  ⟨(R_119Krull.lhom : R_119 →+* LaurentPolynomial ℚ), R_119Krull.lhom_surjective⟩

end DartLean
