module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_145.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000097`: `RING_000144` (Osofsky's Type I ring) `IMAGE_OF` `RING_000145`
(the trivial-extension torch ring). The trivial-extension projection
`TrivSqZeroExt.fstHom R_144 R_144 Mod145 : R_145 →+* R_144` is surjective (it splits along the
inclusion `r ↦ (r, 0)`). -/
@[dart_ring_rel]
theorem RR_97 : ∀ prm : R_144.Param, ImageOf (R_144 prm) (R_145 prm) := fun prm =>
  ⟨(TrivSqZeroExt.fstHom (R_144 prm) (R_144 prm) (Mod145 prm)).toRingHom, fstHom145_surjective⟩

end DartLean
