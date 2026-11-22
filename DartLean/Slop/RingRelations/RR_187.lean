module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000187`: `RING_000199` (`M_2(ℍ[X])`) `MATRIX_RING_OF` `RING_000198` (`ℍ[X]`).
`R_199 := Matrix (Fin 2) (Fin 2) R_198` literally. -/
@[dart_ring_rel]
theorem RR_187 : MatrixRingOf R_199 R_198 := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
