module

public import DartLean.Slop.Rings.R_109.Def
public import DartLean.Slop.Rings.R_109.Cardinality

@[expose] public section

namespace DartLean

/-- DART's `DIM_000003` (cardinality) for `RING_000109`, Cozzens' simple V-domain
`𝔽̄₂[t, t⁻¹; Frobenius]`: **`ℵ₀`**.  Cardinality is symmetric, so both of DART's recorded values
are this statement. -/
@[dart_ring_fact]
theorem R_109_card_eq : Cardinal.mk R_109.{u} = Cardinal.aleph0 := by
  have h1 : Countable R_109.{u} := R_109_countable
  have h2 : Infinite R_109.{u} := R_109_infinite
  exact Cardinal.mk_eq_aleph0 R_109.{u}

end DartLean
