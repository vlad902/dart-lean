module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_147.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000098`: `RING_000145` (the trivial-extension torch ring) `IMAGE_OF`
`RING_000147` (`R_145 × R_145`). The first-coordinate projection `RingHom.fst R_145 R_145` is
surjective, splitting along `r ↦ (r, 0)`. -/
@[dart_ring_rel]
theorem RR_98 : ∀ prm : R_144.Param, ImageOf (R_145 prm) (R_147 prm) := fun prm =>
  ⟨RingHom.fst (R_145 prm) (R_145 prm), fun r => ⟨(r, 0), rfl⟩⟩

end DartLean
