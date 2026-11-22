module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_197.Def

@[expose] public section

namespace DartLean

universe u

/-- `RINGRELATION_000191`: `RING_000197` (non-Ore matrix ring over an Ore base ring)
`MORITA_EQ_TO` `RING_000196` (base ring for `R_197`), for every parameter. -/
@[dart_ring_rel]
theorem RR_191 (prm : R_196.Param.{u}) : MoritaEqTo (R_197 prm) (R_196 prm) :=
  MatrixPatterns.moritaEqTo (by norm_num)

end DartLean
