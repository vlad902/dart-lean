module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Rings.R_85.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000058`: `RING_000002` (ℚ) `SUBRING_OF` `RING_000085` (ℚ_2). `Rat.castHom` is
injective since `ℚ` is a division ring. -/
@[dart_ring_rel]
theorem RR_58 : SubringOf R_2 R_85 :=
  ⟨Rat.castHom (Padic 2), RingHom.injective _⟩

end DartLean
