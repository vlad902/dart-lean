module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_203.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000199`: `RING_000203` (non-IC matrix ring over an IC ring) `MORITA_EQ_TO`
`RING_000202` (the real 2-sphere ring), via `IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_199 : MoritaEqTo R_203 R_202 := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
