module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_191.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000170`: `RING_000191` (non strongly π-regular matrix ring over a strongly
π-regular ring) `MORITA_EQ_TO` `RING_000190` (strongly π-regular base ring).
`R_191 := Matrix (Fin 2) (Fin 2) R_190`, Morita equivalent to `R_190` via
`IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_170 (prm : R_190.Param) : MoritaEqTo (R_191 prm) (R_190 prm) := MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
