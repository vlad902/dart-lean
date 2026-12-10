module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_191

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000655`: `RING_000196` `MORITA_EQ_TO` `RING_000197`, for every parameter:
symmetry of `RR_191`. -/
@[dart_ring_rel]
theorem RR_655 (prm : R_196.Param.{u}) : MoritaEqTo (R_196 prm) (R_197 prm) := (RR_191 prm).symm

end DartLean
