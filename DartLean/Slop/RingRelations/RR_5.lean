module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Slop.Rings.R_7.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000005`: `RING_000036` (`ℤ + xℚ[x]`) `SUBRING_OF` `RING_000007` (`ℚ[x]`).
`R_36` is by definition a subring of `Polynomial ℚ = R_7`; the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_5 : SubringOf R_36 R_7 :=
  ⟨R_36.subtype, Subtype.val_injective⟩

end DartLean
