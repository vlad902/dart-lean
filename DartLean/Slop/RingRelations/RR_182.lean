module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_187.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000182`: `RING_000186` (base ring for `R_187`) `CORNER_OF` `RING_000187`
(non lift/rad matrix ring over a lift/rad base ring): `R_186` is the corner ring of
`R_187 = Matrix (Fin 2) (Fin 2) R_186` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_182 : CornerOf R_186 R_187 := MatrixPatterns.cornerOf (by norm_num)

end DartLean
