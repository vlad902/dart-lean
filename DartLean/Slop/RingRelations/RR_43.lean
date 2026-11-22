module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_145.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000043`: `RING_000144` (Osofsky's Type I ring) `SUBRING_OF` `RING_000145`
(the trivial-extension torch ring `T(R_144, Q/S_ℳ)`). The canonical inclusion
`TrivSqZeroExt.inlHom R_144 Mod145 : R_144 →+* R_145`, `r ↦ (r, 0)`, is injective. -/
@[dart_ring_rel]
theorem RR_43 : ∀ prm : R_144.Param, SubringOf (R_144 prm) (R_145 prm) := fun prm =>
  ⟨TrivSqZeroExt.inlHom (R_144 prm) (Mod145 prm), TrivSqZeroExt.inl_injective⟩

end DartLean
