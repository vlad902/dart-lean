module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_14.Def
public import DartLean.Slop.Rings.R_12.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000014`: `RING_000014` (`T_n(ℚ)`) `SUBRING_OF` `RING_000012` (`M_n(ℚ)`), for
every parameter `n`: `R_14 p = UpperTri.UT p.n ℚ ≤ Matrix (Fin p.n) (Fin p.n) ℚ = R_12 ⟨p.n, ..⟩`
via the subring inclusion. -/
@[dart_ring_rel]
theorem RR_14 (p : R_14.Param) : SubringOf (R_14 p) (R_12 ⟨p.n, p.one_lt_n⟩) :=
  MatrixPatterns.subringOfUT p.n

end DartLean
