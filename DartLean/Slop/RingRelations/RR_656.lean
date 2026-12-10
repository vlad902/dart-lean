module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_190

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000656`: `RING_000198` `MORITA_EQ_TO` `RING_000199`: symmetry of `RR_190`. -/
@[dart_ring_rel]
theorem RR_656 : MoritaEqTo R_198 R_199 := RR_190.symm

end DartLean
