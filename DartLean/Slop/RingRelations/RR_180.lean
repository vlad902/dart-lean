module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_197.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000180`: `RING_000196` (base ring for `R_197`) `CORNER_OF` `RING_000197`
(non-Ore matrix ring over an Ore base ring), for every parameter: `R_196 prm` is the corner ring
of `R_197 prm = Matrix (Fin 2) (Fin 2) (R_196 prm)` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_180 (prm : R_196.Param.{u}) : CornerOf (R_196 prm) (R_197 prm) :=
  MatrixPatterns.cornerOf (by norm_num)

end DartLean
