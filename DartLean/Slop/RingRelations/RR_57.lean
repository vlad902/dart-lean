module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_85.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000057`: `RING_000085 RING_OF_QUOTIENTS_OF RING_000084`,
`ℚ_2 ≅ FractionRing (ℤ_2)`, via `PadicInt.isFractionRing` and
uniqueness of fraction fields. -/
@[dart_ring_rel]
theorem RR_57 : RingOfQuotientsOf R_85 R_84 :=
  ⟨(FractionRing.algEquiv (PadicInt 2) (Padic 2)).toRingEquiv.symm⟩

end DartLean
