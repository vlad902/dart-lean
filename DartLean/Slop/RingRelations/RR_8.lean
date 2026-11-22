module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Rings.R_3.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000008`: `RING_000002` (ℚ) `SUBRING_OF` `RING_000003` (ℝ). `Rat.castHom ℝ` is
injective since `ℚ` is a division ring (`IsSimpleRing`) and `ℝ` is nontrivial. -/
@[dart_ring_rel]
theorem RR_8 : SubringOf R_2 R_3 :=
  ⟨Rat.castHom ℝ, RingHom.injective _⟩

end DartLean
