module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_203.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000197`: `RING_000202` (the real 2-sphere ring) `CORNER_OF` `RING_000203`
(non-IC matrix ring over an IC ring): `R_202` is the corner ring of
`R_203 = Matrix (Fin 3) (Fin 3) R_202` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_197 : CornerOf R_202 R_203 := MatrixPatterns.cornerOf (by norm_num)

end DartLean
