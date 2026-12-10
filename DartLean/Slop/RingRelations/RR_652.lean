module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_24

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000652`: `RING_000172` `MORITA_EQ_TO` `RING_000171` (Bergman's rings), for every
base field: symmetry of `RR_24`. -/
@[dart_ring_rel]
theorem RR_652 (prm : R_171.Param.{u}) : MoritaEqTo (R_172 prm) (R_171 prm) := (RR_24 prm).symm

end DartLean
