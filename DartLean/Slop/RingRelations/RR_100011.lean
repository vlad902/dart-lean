module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_102.Def

@[expose] public section

namespace DartLean

/-- `RING_000011` (`M_n(F_2)`) `MATRIX_RING_OF` `RING_000102` (`ℤ/(2)`), for every parameter.
`R_11 prm := Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)` and `R_102 := ZMod 2` literally. Not in
DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100011 (prm : R_11.Param) : MatrixRingOf (R_11 prm) R_102 :=
  MatrixPatterns.matrixRingOf (B := ZMod 2) (by have := prm.one_lt_n; omega)

end DartLean
