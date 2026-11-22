module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.TriangularProjections
public import DartLean.Slop.Rings.R_78.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000102`: `RING_000057` (`∏_{i=1}^∞ 𝔽₂`) `IMAGE_OF` `RING_000078` (Page's
left-not-right FPF ring, the triangular ring `[[Q_78, D_78], [0, R_78N]]` with
`Q_78 = R_57` (`Q_78_eq_R_57`)). The corner projection onto the top-left entry `A = Q_78` is
surjective. -/
@[dart_ring_rel]
theorem RR_102 : ∀ prm : R_78.Param, ImageOf R_57 (R_78 prm) := fun prm =>
  ⟨Triangular.projA (A := Q_78) (B := D_78 prm) (N := R_78N prm),
    Triangular.projA_surjective (A := Q_78) (B := D_78 prm) (N := R_78N prm)⟩

end DartLean
