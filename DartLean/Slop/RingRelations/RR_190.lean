module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000190`: `RING_000199` (`M_2(ℍ[X])`) `MORITA_EQ_TO` `RING_000198` (`ℍ[X]`),
via `IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_190 : MoritaEqTo R_199 R_198 := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
