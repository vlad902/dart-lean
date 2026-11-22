module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Rings.R_2.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000200`: `RING_000012` (`M_n(ℚ)`) `MORITA_EQ_TO` `RING_000002` (`ℚ`), for
every parameter, via `IsMoritaEquivalent.matrix`. -/
@[dart_ring_rel]
theorem RR_200 (prm : R_12.Param) : MoritaEqTo (R_12 prm) R_2 :=
  MatrixPatterns.moritaEqTo (by have := prm.one_lt_n; omega)

end DartLean
