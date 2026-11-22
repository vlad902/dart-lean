module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_44.Def
public import DartLean.Slop.Rings.R_15.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000012`: `RING_000044` (Bass's right-not-left perfect ring) `SUBRING_OF`
`RING_000015` (the full linear ring of a countable-dimensional vector space).
`R_44` is by definition a subalgebra of `End ℚ (ℕ →₀ ℚ) = R_15`; the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_12 : SubringOf R_44 R_15 :=
  ⟨(R_44Subalg.val : R_44Subalg →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ)).toRingHom, Subtype.val_injective⟩

end DartLean
