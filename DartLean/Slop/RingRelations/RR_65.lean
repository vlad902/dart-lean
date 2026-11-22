module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_70.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000065`: `RING_000070` (Bergman's exchange ring that isn't clean) `SUBRING_OF`
`RING_000015` (the full linear ring of a countable-dimensional vector space).
`R_70` is by definition a subring of `End ℚ (ℕ →₀ ℚ) = R_15`; the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_65 : SubringOf R_70 R_15 :=
  ⟨(R_70sub ℚ).subtype, Subtype.val_injective⟩

end DartLean
