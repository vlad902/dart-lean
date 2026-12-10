module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_26.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000344`: `RING_000026` (`M₂(R_110)`) `MORITA_EQ_TO` `RING_000110`, for every
parameter, via `IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_344 (prm : R_26.Param.{u}) : MoritaEqTo (R_26 prm) (R_110 prm) :=
  MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
