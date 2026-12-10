module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_171

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000653`: `RING_000186` `MORITA_EQ_TO` `RING_000187`: symmetry of `RR_171`. -/
@[dart_ring_rel]
theorem RR_653 : MoritaEqTo R_186 R_187 := RR_171.symm

end DartLean
