module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_82.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000018`: `RING_000082` (Bergman's non-unit-regular subring) `SUBRING_OF`
`RING_000081` (Bergman's unit-regular ring) over the same base field `F` (of characteristic 0).
The map is the inclusion `Rsub F ⊆ Qsub F` (`R_82_le_R_81`). -/
@[dart_ring_rel]
theorem RR_18 : ∀ prm : R_82.Param.{u}, SubringOf (R_82 prm) (R_81 prm.toR_81) := fun prm =>
  ⟨Subring.inclusion (R_82_le_R_81 prm), Subring.inclusion_injective (R_82_le_R_81 prm)⟩

end DartLean
