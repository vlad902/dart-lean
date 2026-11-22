module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_204.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000202`: `RING_000169` (Kerr's Goldie ring with non-Goldie matrix ring)
`CORNER_OF` `RING_000204` (Kerr's non-Goldie matrix ring): `R_169` is the corner ring of
`R_204 = Matrix (Fin 2) (Fin 2) R_169` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_202 : CornerOf R_169 R_204 := MatrixPatterns.cornerOf (by norm_num)

end DartLean
