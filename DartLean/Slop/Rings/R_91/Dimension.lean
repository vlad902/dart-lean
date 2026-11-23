module

public import DartLean.Slop.Rings.R_91.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import DartLean.Slop.Dimension.RingKrullDimAux
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

namespace DartLean

section

open Cardinal MvPolynomial

/-- `ℝ[x, y]` has cardinality `𝔠`. -/
theorem cardinalMk_mvPolynomial_fin_two_real :
    #(MvPolynomial (Fin 2) ℝ) = Cardinal.continuum := by
  have h2 : #(Fin 2) ≤ Cardinal.continuum := by
    simpa using (Cardinal.nat_lt_continuum 2).le
  rw [MvPolynomial.cardinalMk_eq_max, Cardinal.mk_real, sup_eq_left.mpr h2,
    sup_eq_left.mpr Cardinal.aleph0_le_continuum]

end

open MvPolynomial
open scoped nonZeroDivisors
open Cardinal MvPolynomial

/-- Krull dimension `1`: `≤ 1` because `ℝ[x, y]` has dimension `2` and `x² + y² − 1` is a
nonzerodivisor, and `≥ 1` because a domain of dimension `≤ 0` is a field. -/
@[dart_ring_fact]
theorem R_91_krullDim_eq : ringClassicalKrullDim R_91 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hupper : ringKrullDim R_91 ≤ 1 := by
    refine le_one_of_add_one_le_two ?_
    have hnzd : f_91 ∈ (MvPolynomial (Fin 2) ℝ)⁰ := mem_nonZeroDivisors_of_ne_zero f_91_ne_zero
    have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
    rw [ringKrullDim_mvPolynomial_fin_two_real] at h
    exact h
  refine le_antisymm hupper ?_
  by_contra hlt
  rw [not_le] at hlt
  have h0 : ringKrullDim R_91 ≤ 0 := Order.le_of_lt_succ hlt
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h0
  exact R_91_not_isField Ring.KrullDimLE.isField_of_isDomain

/-- DART's `DIM_000003` (cardinality) for `RING_000091`, the real circle ring
`ℝ[x, y]/(x² + y² − 1)`: **`𝔠`**.

*Upper bound* (the free direction): `R_91` is a quotient of `ℝ[x, y]`, which has cardinality `𝔠`.
*Lower bound* (the one with content): the constants inject, `π_91_C_injective`, because
evaluation at the circle point `(0, 1)` retracts them. -/
@[dart_ring_fact]
theorem R_91_card_eq : #R_91 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have h := Cardinal.mk_le_of_surjective π_91_surjective
    rwa [cardinalMk_mvPolynomial_fin_two_real] at h
  · have h := Cardinal.mk_le_of_injective π_91_C_injective
    rwa [Cardinal.mk_real] at h

/-- DART's `DIM_000003` for `RING_000091`, **right** cell: also `𝔠`, since `#Rᵐᵒᵖ = #R`. -/
@[dart_ring_fact]
theorem R_91_card_op_eq : #(R_91ᵐᵒᵖ) = Cardinal.continuum := by
  rw [Cardinal.mk_mulOpposite]; exact R_91_card_eq

/-! ## `DIM_000005` (weak global dimension) for `RING_000091`, `ℝ[x,y]/(x²+y²−1)`

`R_91` is a Dedekind domain that is not a field, so every ideal is projective
(`P_70.left R_91`) and it is not semisimple; hence its weak global dimension is `1`. -/

end DartLean
