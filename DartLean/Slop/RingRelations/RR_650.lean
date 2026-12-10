module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_344

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000650`: `RING_000110` `MORITA_EQ_TO` `RING_000026` (`M₂(R_110)`), for every
parameter: symmetry of `RR_344`. -/
@[dart_ring_rel]
theorem RR_650 (prm : R_26.Param.{u}) : MoritaEqTo (R_110 prm) (R_26 prm) := (RR_344 prm).symm

end DartLean
