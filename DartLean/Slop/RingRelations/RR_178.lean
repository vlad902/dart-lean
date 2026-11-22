module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_197.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000178`: `RING_000197` (non-Ore matrix ring over an Ore base ring)
`MATRIX_RING_OF` `RING_000196` (base ring for `R_197`), for every parameter.
`R_197 prm := Matrix (Fin 2) (Fin 2) (R_196 prm)` literally. -/
@[dart_ring_rel]
theorem RR_178 (prm : R_196.Param.{u}) : MatrixRingOf (R_197 prm) (R_196 prm) :=
  MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
