module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Rings.R_2.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000007`: `RING_000001` (ℤ) `SUBRING_OF` `RING_000002` (ℚ). The inclusion
`Int.castRingHom ℚ` is injective. -/
@[dart_ring_rel]
theorem RR_7 : SubringOf R_1 R_2 :=
  ⟨Int.castRingHom ℚ, Int.cast_injective (α := ℚ)⟩

end DartLean
