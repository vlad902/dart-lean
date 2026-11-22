module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_203.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000196`: `RING_000203` (non-IC matrix ring over an IC ring) `MATRIX_RING_OF`
`RING_000202` (the real 2-sphere ring). `R_203 := Matrix (Fin 3) (Fin 3) R_202` literally. -/
@[dart_ring_rel]
theorem RR_196 : MatrixRingOf R_203 R_202 := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
