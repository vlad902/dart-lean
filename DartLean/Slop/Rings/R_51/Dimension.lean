module

public import DartLean.Slop.Rings.R_51.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal NNReal AddMonoidAlgebra

namespace DartLean

/-- `#ℝ≥0 ≤ 𝔠`: the nonnegative reals are a subtype of `ℝ`. -/
theorem cardinalMk_nnreal_le_continuum : #ℝ≥0 ≤ Cardinal.continuum := by
  have h := Cardinal.mk_le_of_injective NNReal.coe_injective
  rwa [Cardinal.mk_real] at h

/-- `𝔽₂[ℝ≥0]` has cardinality `𝔠`: it is `ℝ≥0 →₀ 𝔽₂` as a type, and `ℝ≥0` is infinite. -/
theorem cardinalMk_addMonoidAlgebra_zmod_two_nnreal_le :
    #(AddMonoidAlgebra (ZMod 2) ℝ≥0) ≤ Cardinal.continuum := by
  have h2 : #(ZMod 2) ≤ Cardinal.continuum := by
    simpa using (Cardinal.nat_lt_continuum 2).le
  calc #(AddMonoidAlgebra (ZMod 2) ℝ≥0)
      = #(ℝ≥0 →₀ ZMod 2) := Cardinal.mk_congr AddMonoidAlgebra.coeffEquiv
    _ = max #ℝ≥0 #(ZMod 2) := Cardinal.mk_finsupp_of_infinite ℝ≥0 (ZMod 2)
    _ ≤ Cardinal.continuum := max_le cardinalMk_nnreal_le_continuum h2

/-- DART's `DIM_000003` (cardinality) for `RING_000051`, the interval monoid ring
`𝔽₂[ℝ≥0]/(X^g : g > 1)`: **`𝔠`**.

*Upper bound*: `R_51` is a quotient of `𝔽₂[ℝ≥0] ≃ (ℝ≥0 →₀ 𝔽₂)`, of cardinality
`max #ℝ≥0 2 = 𝔠` — this is the direction needing the support-finiteness bound
(`Cardinal.mk_finsupp_of_infinite`).
*Lower bound*: `R_51_continuum_le_card`, the monomials `X^t` for `t ∈ [0, 1]`. -/
@[dart_ring_fact]
theorem R_51_card_eq : #R_51 = Cardinal.continuum := by
  refine le_antisymm ?_ R_51_continuum_le_card
  have hsurj : Function.Surjective
      (Ideal.Quotient.mk I_51 : AddMonoidAlgebra (ZMod 2) ℝ≥0 → R_51) :=
    Ideal.Quotient.mk_surjective
  exact (Cardinal.mk_le_of_surjective hsurj).trans
    cardinalMk_addMonoidAlgebra_zmod_two_nnreal_le

/-- DART's `DIM_000003` for `RING_000051`, **right** cell: also `𝔠`, since `#Rᵐᵒᵖ = #R`. -/
@[dart_ring_fact]
theorem R_51_card_op_eq : #(R_51ᵐᵒᵖ) = Cardinal.continuum := by
  rw [Cardinal.mk_mulOpposite]; exact R_51_card_eq

/-! # `DIM_000002` (composition length) for `RING_000051`: `∞` on both sides

`R_51 = 𝔽₂[ℝ≥0]/(X^t : t > 1)` fails the descending chain condition on annihilators
(`not_P_90_left_R_51` / `not_P_90_right_R_51`: the annihilators of `X^{sₙ}` with `sₙ = 1/2 + 1/(n+2)`
strictly decrease) — this is DART's own recorded reason for `PROP_000090`, and it is exactly
DART's stated route to `PROP_000063` being false on the right ("Logic 6: Artinian on the right
===> DCC annihilator on the right").  Left annihilators are left ideals, so an Artinian ring
satisfies DCC on them (`length_self_eq_top_of_not_P_90_left`).

The Krull-dimension route is unavailable: `R_51` is a commutative local ring with
`ringKrullDim R_51 = 0`. -/

end DartLean
