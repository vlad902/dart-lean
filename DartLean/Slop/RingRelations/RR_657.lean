module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_199

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000657`: `RING_000202` `MORITA_EQ_TO` `RING_000203`: symmetry of `RR_199`. -/
@[dart_ring_rel]
theorem RR_657 : MoritaEqTo R_202 R_203 := RR_199.symm

end DartLean
