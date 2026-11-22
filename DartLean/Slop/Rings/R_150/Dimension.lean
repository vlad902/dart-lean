module

public import DartLean.Slop.Rings.R_150.Def
public import DartLean.Slop.Dimension.RingKrullDimProd
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.ChainConditions.ProdUniform
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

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
