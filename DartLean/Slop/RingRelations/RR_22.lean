module

public import DartLean.Slop.RingRelations.RR_20
public import DartLean.Slop.Matrix.CornerMorita

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000022`: `RING_000170` (basic ring of Nakayama's QF ring) `MORITA_EQ_TO`
`RING_000072` (Nakayama's quasi-Frobenius ring that isn't Frobenius): the full corner
`e_72_isIdempotentElem.Corner = R_170` is Morita equivalent to `R_72`
(`Corner.corner_isMoritaEquivalent`, using fullness `e_72_full` from `RR_20`). -/
@[dart_ring_rel]
theorem RR_22 : MoritaEqTo R_170 R_72 :=
  (Corner.corner_isMoritaEquivalent e_72_isIdempotentElem e_72_full).symm

end DartLean
