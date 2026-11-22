module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_187.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000171`: `RING_000187` (non lift/rad matrix ring over a lift/rad base ring)
`MORITA_EQ_TO` `RING_000186` (base ring for `R_187`). `R_187 := Matrix (Fin 2) (Fin 2) R_186`,
Morita equivalent to `R_186` via `IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_171 : MoritaEqTo R_187 R_186 := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
