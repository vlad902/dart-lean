module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_187.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000168`: `RING_000187` (non lift/rad matrix ring over a lift/rad base ring)
`MATRIX_RING_OF` `RING_000186` (base ring for `R_187`). `R_187 := Matrix (Fin 2) (Fin 2) R_186`
literally. -/
@[dart_ring_rel]
theorem RR_168 : MatrixRingOf R_187 R_186 := MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
