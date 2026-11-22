module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_85.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000056`: `RING_000084` (ℤ_2) `SUBRING_OF` `RING_000085` (ℚ_2). `PadicInt.isFractionRing`
gives `IsFractionRing (PadicInt 2) (Padic 2)`, so the structure map is injective. -/
@[dart_ring_rel]
theorem RR_56 : SubringOf R_84 R_85 :=
  ⟨algebraMap (PadicInt 2) (Padic 2), IsFractionRing.injective (PadicInt 2) (Padic 2)⟩

end DartLean
