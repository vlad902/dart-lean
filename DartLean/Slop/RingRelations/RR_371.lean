module

public import DartLean.Slop.Framework.SubringOfEnd
public import DartLean.Slop.Rings.R_35.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000371`: `RING_000035` (Shepherdson's domain) `SUBRING_OF` `RING_000015` (the full
linear ring `End_ℚ(ℚ^(ℕ))`): `R_35` is a nontrivial countable `ℚ`-algebra, so its regular
representation on `ℕ →₀ R_35` (a `ℚ`-space of dimension `ℵ₀`) is faithful. -/
@[dart_ring_rel]
theorem RR_371 : SubringOf R_35 R_15 := SubringOfEnd.subringOf_R_15 R_35

end DartLean
