module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000188`: `RING_000198` (`ℍ[X]`) `CORNER_OF` `RING_000199` (`M_2(ℍ[X])`):
`R_198` is the corner ring of `R_199 = Matrix (Fin 2) (Fin 2) R_198` at the matrix unit `E₀₀`. -/
@[dart_ring_rel]
theorem RR_188 : CornerOf R_198 R_199 := MatrixPatterns.cornerOf (by norm_num)

end DartLean
