module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_204.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000204`: `RING_000204` (Kerr's non-Goldie matrix ring) `MORITA_EQ_TO`
`RING_000169` (Kerr's Goldie ring with non-Goldie matrix ring), via
`IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_204 : MoritaEqTo R_204 R_169 := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
