module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_40.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000395`: `RING_000040` (`M₂(R_54)`) `MORITA_EQ_TO` `RING_000054`, via
`IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_395 : MoritaEqTo R_40 R_54 := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
