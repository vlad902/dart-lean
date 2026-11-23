module

public import DartLean.Slop.Rings.R_7.Def
public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Etale.Basic

@[expose] public section

/-! # `R_7`: ring-property facts

Proofs of `P_m` facts about `R_7` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-! ### `RING_000007` (`ℚ[x]`) does not have stable range 1

DART's reason, verbatim: "`(1-x)(1+x) - x² = 1` but `1 + x + y x²` can't be a unit for any `y`".
(The sign is a typo for `+`: `(1-x)(1+x) + x² = 1`.)  A unit of `ℚ[x]` is a nonzero constant, so
it has zero `natDegree` and hence vanishing degree-`1` coefficient — but the degree-`1`
coefficient of `1 + x + y x²` is `1` for every `y`, since `y * x²` only contributes in degrees
`≥ 2`. -/

/-- `PROP_000027` (stable range 1) fails for `RING_000007` (`ℚ[x]`). -/
@[dart_ring_property]
theorem not_P_27_R_7 : ¬ P_27 R_7 := by
  have key : ∀ y : ℚ[X], ¬ IsUnit (1 + X + y * X ^ 2) := by
    intro y hy
    have hdeg : (1 + X + y * X ^ 2 : ℚ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hy
    have hzero : (1 + X + y * X ^ 2 : ℚ[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    norm_num at hzero
  have hx : (1 - X : ℚ[X]) * (1 + X) + X ^ 2 = 1 := by ring
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_7) (1 + X) (X ^ 2) (1 - X) hx key

end

section

@[dart_ring_property]
theorem P_113_R_7 : P_113 R_7 := by
  dsimp only [R_7]
  classical
  refine P_113.of_euclideanDomain (Polynomial ℚ)
    (fun p => if p = 0 then 0 else p.natDegree + 1) fun p q (h : p.degree < q.degree) => ?_
  have hq : q ≠ 0 := by rintro rfl; simp at h
  by_cases hp : p = 0
  · simp [hp, hq]
  · simp [hp, hq, Polynomial.natDegree_lt_natDegree hp h]

end

section

noncomputable instance R_7_algebraRat : Algebra ℚ R_7 :=
  inferInstanceAs (Algebra ℚ (Polynomial ℚ))

instance R_7_finiteType : Algebra.FiniteType ℚ R_7 :=
  inferInstanceAs (Algebra.FiniteType ℚ (Polynomial ℚ))

end

end DartLean
