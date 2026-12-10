module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_40.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000242`: `RING_000040` (`M₂(R_54)`) `MATRIX_RING_OF` `RING_000054`.
`R_40 := Matrix (Fin 2) (Fin 2) R_54` literally. -/
@[dart_ring_rel]
theorem RR_242 : MatrixRingOf R_40 R_54 := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
