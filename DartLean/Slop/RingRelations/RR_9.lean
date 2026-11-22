module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_3.Def
public import DartLean.Slop.Rings.R_4.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000009`: `RING_000003` (ℝ) `SUBRING_OF` `RING_000004` (ℂ). `Complex.ofRealHom`
is injective since `ℝ` is a division ring and `ℂ` is nontrivial. -/
@[dart_ring_rel]
theorem RR_9 : SubringOf R_3 R_4 :=
  ⟨Complex.ofRealHom, RingHom.injective _⟩

end DartLean
