module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.TriangularProjections
public import DartLean.Slop.Rings.R_20.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000103`: `RING_000017` (field of constructible numbers) `IMAGE_OF`
`RING_000020` (the right-not-left Artinian triangular ring `[[ℚ, k], [0, k]]`, `k = R_17`). The
corner projection onto the bottom-right entry `B = R_17` is surjective. -/
@[dart_ring_rel]
theorem RR_103 : ImageOf R_17 R_20 :=
  ⟨Triangular.projB, Triangular.projB_surjective⟩

end DartLean
