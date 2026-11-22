module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_204.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000201`: `RING_000204` (Kerr's non-Goldie matrix ring) `MATRIX_RING_OF`
`RING_000169` (Kerr's Goldie ring with non-Goldie matrix ring).
`R_204 := Matrix (Fin 2) (Fin 2) R_169` literally. -/
@[dart_ring_rel]
theorem RR_201 : MatrixRingOf R_204 R_169 := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
