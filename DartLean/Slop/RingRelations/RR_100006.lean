module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Rings.R_6.Def

@[expose] public section

namespace DartLean

/-- `RING_000006` (`ℤ[x]`) `POLYNOMIAL_RING_OF` `RING_000001` (`ℤ`): `R_6` and `R_1[X]` agree on the
nose. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100006 : PolynomialRingOf R_6 R_1 :=
  ⟨RingEquiv.refl R_6⟩

end DartLean
