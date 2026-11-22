module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_203.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000198`: `RING_000202` (the real 2-sphere ring) `SUBRING_OF` `RING_000203`
(non-IC matrix ring over an IC ring), via the scalar/diagonal embedding into
`Matrix (Fin 3) (Fin 3) R_202`. -/
@[dart_ring_rel]
theorem RR_198 : SubringOf R_202 R_203 := MatrixPatterns.subringOf (by norm_num)

end DartLean
