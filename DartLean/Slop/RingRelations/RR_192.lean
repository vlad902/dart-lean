module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_201.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000192`: `RING_000199` (`M_2(ℍ[X])`) `SUBRING_OF` `RING_000201` (non-IC
polynomial ring over an IC ring), via the constant embedding `R_199 → R_199[X] = R_201`. -/
@[dart_ring_rel]
theorem RR_192 : SubringOf R_199 R_201 := MatrixPatterns.subringOfPolynomial

end DartLean
