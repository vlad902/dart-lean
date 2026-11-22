module

public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_16.Def
public import DartLean.Slop.Rings.R_11.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000072`: `RING_000016` (`T_n(F_2)`) `SUBRING_OF` `RING_000011` (`M_n(F_2)`),
for every parameter `n`: `R_16 p = UpperTri.UT p.n (ZMod 2) ≤ Matrix (Fin p.n) (Fin p.n) (ZMod 2)
= R_11 ⟨p.n, ..⟩` via the subring inclusion. -/
@[dart_ring_rel]
theorem RR_72 (p : R_16.Param) : SubringOf (R_16 p) (R_11 ⟨p.n, p.one_lt_n⟩) :=
  MatrixPatterns.subringOfUT p.n

end DartLean
