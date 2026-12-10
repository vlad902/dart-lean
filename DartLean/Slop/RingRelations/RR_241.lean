module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_26.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000241`: `RING_000026` (`M₂(R_110)`) `MATRIX_RING_OF` `RING_000110`, for every
parameter. `R_26 prm := Matrix (Fin 2) (Fin 2) (R_110 prm)` literally. -/
@[dart_ring_rel]
theorem RR_241 (prm : R_26.Param.{u}) : MatrixRingOf (R_26 prm) (R_110 prm) :=
  MatrixPatterns.matrixRingOf (by norm_num)

end DartLean
