module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_191.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000169`: `RING_000191` (non strongly π-regular matrix ring over a strongly
π-regular ring) `MATRIX_RING_OF` `RING_000190` (strongly π-regular base ring).
`R_191 := Matrix (Fin 2) (Fin 2) R_190` literally. -/
@[dart_ring_rel]
theorem RR_169 (prm : R_190.Param) : MatrixRingOf (R_191 prm) (R_190 prm) := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
