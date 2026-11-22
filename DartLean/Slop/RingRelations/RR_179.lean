module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Rings.R_2.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000179`: `RING_000012` (`M_n(ℚ)`) `MATRIX_RING_OF` `RING_000002` (`ℚ`), for
every parameter. `R_12 prm := Matrix (Fin prm.n) (Fin prm.n) ℚ` and `R_2 := ℚ` literally. -/
@[dart_ring_rel]
theorem RR_179 (prm : R_12.Param) : MatrixRingOf (R_12 prm) R_2 :=
  MatrixPatterns.matrixRingOf (by have := prm.one_lt_n; omega)

end DartLean
