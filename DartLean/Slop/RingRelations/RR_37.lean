module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_101.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000037`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000101` (`ℚ(x)`).
`RatFunc ℚ` is by construction the fraction field of `ℚ[x]`, so its structure map is
injective. -/
@[dart_ring_rel]
theorem RR_37 : SubringOf R_7 R_101 :=
  show SubringOf (Polynomial ℚ) (RatFunc ℚ) from
    ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ), IsFractionRing.injective _ _⟩

end DartLean
