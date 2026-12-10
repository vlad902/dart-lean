module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_170

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000654`: `RING_000190` `MORITA_EQ_TO` `RING_000191`, for every parameter:
symmetry of `RR_170`. -/
@[dart_ring_rel]
theorem RR_654 (prm : R_190.Param) : MoritaEqTo (R_190 prm) (R_191 prm) := (RR_170 prm).symm

end DartLean
