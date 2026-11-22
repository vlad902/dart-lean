module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_191.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000181`: `RING_000190` (strongly π-regular base ring) `CORNER_OF`
`RING_000191` (non strongly π-regular matrix ring over a strongly π-regular ring): `R_190` is
the corner ring of `R_191 = Matrix (Fin 2) (Fin 2) R_190` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_181 (prm : R_190.Param) : CornerOf (R_190 prm) (R_191 prm) := MatrixPatterns.cornerOf (by norm_num)

end DartLean
