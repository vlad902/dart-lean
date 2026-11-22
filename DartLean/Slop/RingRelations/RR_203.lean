module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_204.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000203`: `RING_000169` (Kerr's Goldie ring with non-Goldie matrix ring)
`SUBRING_OF` `RING_000204` (Kerr's non-Goldie matrix ring), via the scalar/diagonal embedding
into `Matrix (Fin 2) (Fin 2) R_169`. -/
@[dart_ring_rel]
theorem RR_203 : SubringOf R_169 R_204 := MatrixPatterns.subringOf (by norm_num)

end DartLean
