module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_4.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000011`: `RING_000001` (ℤ) `SUBRING_OF` `RING_000004` (ℂ). -/
@[dart_ring_rel]
theorem RR_11 : SubringOf R_1 R_4 :=
  ⟨Int.castRingHom ℂ, Int.cast_injective (α := ℂ)⟩

end DartLean
