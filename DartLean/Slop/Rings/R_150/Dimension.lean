module

public import DartLean.Slop.Rings.R_150.Def
public import DartLean.Slop.Dimension.RingKrullDimProd
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.ChainConditions.ProdUniform
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000150`, the **10-adic numbers**:
**`1`** on both sides (DART records the cell as raw input; the ring is commutative, so the two
sides are the same statement).

`R_150 = ℤ₂ × ℤ₅` by the Chinese Remainder Theorem (`Rings/R_150/Def.lean`), each factor is a
discrete valuation ring, hence of Krull dimension `1`
(`IsDiscreteValuationRing.ringKrullDim_eq_one`), and `ringKrullDim_prod` gives
`dim (ℤ₂ × ℤ₅) = max 1 1 = 1`.

(The two *maximal* ideals `(2) × ℤ₅` and `ℤ₂ × (5)` both have height `1`; the two *minimal*
primes are `0 × ℤ₅` and `ℤ₂ × 0`.  Note the ring is **not** a domain, so none of Mathlib's
domain-shaped dimension-one criteria applies directly — the product decomposition is what does
the work.) -/
@[dart_ring_fact]
theorem R_150_krullDim_eq : ringClassicalKrullDim R_150 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have h2 : ringKrullDim (PadicInt 2) = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one _
  have h5 : ringKrullDim (PadicInt 5) = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one _
  change ringKrullDim (PadicInt 2 × PadicInt 5) = 1
  rw [ringKrullDim_prod, h2, h5, max_self]

/-- **`#R_150 = 𝔠`** (DART `DIM_000003`): `ℤ₂ × ℤ₅`, each factor of cardinality `𝔠`. -/
@[dart_ring_fact]
theorem R_150_card_eq : Cardinal.mk R_150 = Cardinal.continuum := by
  change Cardinal.mk (PadicInt 2 × PadicInt 5) = _
  rw [Cardinal.mk_prod, mk_padicInt, mk_padicInt]
  simp

/-- **`udim R_150 = 2`** (`DIM_000006`): `R_150 = ℤ₂ × ℤ₅`, a product of two domains, each uniform
(`ProdUniform.udim_prod_eq_two`).  The ring is commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_150_udim_eq : udim R_150 R_150 = 2 :=
  ProdUniform.udim_prod_eq_two (A := PadicInt 2) (B := PadicInt 5)
    (ProdUniform.isUniform_top_of_isDomain _) (ProdUniform.isUniform_top_of_isDomain _)

end DartLean
