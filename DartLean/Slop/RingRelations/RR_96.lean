module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.TriangularProjections
public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_57.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000096`: `RING_000057` (`∏_{i=1}^∞ 𝔽₂`) `IMAGE_OF` `RING_000039` (Chase's
left-not-right semihereditary ring, the triangular ring `[[A_39, S_39], [0, S_39]]` with
`S_39 = ∀ _ : ℕ, 𝔽₂` literally `R_57`). The corner projection onto the bottom-right entry
`B = S_39` is surjective. -/
@[dart_ring_rel]
theorem RR_96 : ∀ prm : R_39.Param, ImageOf R_57 (R_39 prm) := fun prm =>
  ⟨Triangular.projB (A := A_39 prm) (B := S_39) (N := R_39N prm),
    Triangular.projB_surjective (A := A_39 prm) (B := S_39) (N := R_39N prm)⟩

end DartLean
