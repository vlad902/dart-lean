module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_204

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000651`: `RING_000169` `MORITA_EQ_TO` `RING_000204`: symmetry of `RR_204`. -/
@[dart_ring_rel]
theorem RR_651 : MoritaEqTo R_169 R_204 := RR_204.symm

end DartLean
