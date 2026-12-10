module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_200

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000648`: `RING_000002` (`ℚ`) `MORITA_EQ_TO` `RING_000012` (`M_n(ℚ)`), for every
parameter: symmetry of `RR_200`. -/
@[dart_ring_rel]
theorem RR_648 (prm : R_12.Param) : MoritaEqTo R_2 (R_12 prm) := (RR_200 prm).symm

end DartLean
