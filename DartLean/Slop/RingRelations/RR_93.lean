module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.TriangularProjections
public import DartLean.Slop.Rings.R_46.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000093`: `RING_000069` (`ℤ_{(2)}`) `IMAGE_OF` `RING_000046` (Varadarajan's
left-not-right coHopfian ring, the triangular ring `[[𝔽₂, ℤ_{(2)}], [0, ℤ_{(2)}]]`). The corner
projection onto the bottom-right entry `B = R_69` is surjective. -/
@[dart_ring_rel]
theorem RR_93 : ImageOf R_69 R_46 :=
  ⟨Triangular.projB, Triangular.projB_surjective⟩

end DartLean
