module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_36.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_151.Def
public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.Tactic.Abel

@[expose] public section

namespace DartLean

/-! # Refuting properties from matrix units over an arbitrary base

`DartLean/Slop/Matrix/MatrixUnitRefutations.lean` collects the refutations DART derives from a supply of
`ω × ω` matrix units, but phrases them through a ring hom into `Module.End ℚ (ℕ →₀ ℚ)`, which
restricts it to rings over a base containing `ℚ`.  This file is the base-free counterpart: the
hypotheses are the matrix-unit relations *in `R` itself*, so nothing about the base is assumed
(they work in characteristic `2`, and for a free parameter field).

**No injectivity.**  The `ℚ`-model versions all carry a `Function.Injective φ` hypothesis, which
is needed there only to transport the relations from `End ℚ (ℕ →₀ ℚ)` back to `R`.  Stating the
relations in `R` to begin with removes it: every refutation below is proved from
`UpperMatrixUnits` alone.  (`MatrixUnitRefutations.lean` keeps the old names as thin
specializations, so its signatures are unchanged.)

**Only strictly-upper units are assumed.**  `UpperMatrixUnits` requires `E i j * E k l = δ_{jk}
E i l` and `E i j ≠ 0` for `i < j` only — the supply an upper triangular ring such as
`RING_000176` (`T_ω(k)`) actually has.  That index range is closed under the products used:
`i < j = k < l` gives `i < l`.  A ring with a full `ω × ω` system supplies it by ignoring the
side conditions.
-/

namespace AbstractMatrixUnits

universe u

variable {R : Type u} [Ring R]

/-- **A strictly-upper-triangular system of `ω × ω` matrix units in `R`.**  `E i j` is the
matrix unit `E_{ij}` for `i < j`; nothing is assumed about `E i j` for `i ≥ j`, and in particular
no diagonal idempotents are required.  This is what a ring like `RING_000176` (`T_ω(k)`) supplies,
and it is all seven refutations below need. -/
structure UpperMatrixUnits (R : Type u) [Ring R] (E : ℕ → ℕ → R) : Prop where
  /-- `E_{ij} E_{kl} = δ_{jk} E_{il}`, on strictly-upper indices. -/
  mul_eq : ∀ i j k l : ℕ, i < j → k < l → E i j * E k l = if j = k then E i l else 0
  /-- Every strictly-upper matrix unit is nonzero. -/
  ne_zero : ∀ i j : ℕ, i < j → E i j ≠ 0

variable {E : ℕ → ℕ → R}

/-- `E₀₁` is a nonzero square-zero element. -/
theorem exists_sq_eq_zero_of_upperMatrixUnits (hE : UpperMatrixUnits R E) :
    ∃ a : R, a ≠ 0 ∧ a * a = 0 :=
  ⟨E 0 1, hE.ne_zero 0 1 (by omega), by
    rw [hE.mul_eq 0 1 0 1 (by omega) (by omega), ite_eq_right (by omega)]⟩

/-- `PROP_000008` ("domain") fails: `E₀₁² = 0` with `E₀₁ ≠ 0`. -/
theorem not_P_8_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_8 R := by
  dsimp [P_8]
  intro h
  obtain ⟨a, ha0, hasq⟩ := exists_sq_eq_zero_of_upperMatrixUnits hE
  rcases mul_eq_zero.mp hasq with h0 | h0 <;> exact ha0 h0

/-- `PROP_000010` ("reduced") fails. -/
theorem not_P_10_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_10 R := by
  dsimp [P_10]
  intro h
  obtain ⟨a, ha0, hasq⟩ := exists_sq_eq_zero_of_upperMatrixUnits hE
  exact ha0 (h.eq_zero a ⟨2, by rw [pow_two]; exact hasq⟩)

/-- `PROP_000151` fails. -/
theorem not_P_151_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_151 R := by
  dsimp [P_151]
  intro h
  obtain ⟨a, ha0, hasq⟩ := exists_sq_eq_zero_of_upperMatrixUnits hE
  obtain ⟨n, hn, heq⟩ := h a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pow_add, pow_two, hasq, mul_zero] at heq
  exact ha0 heq.symm

/-- `PROP_000152` fails. -/
theorem not_P_152_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_152 R := by
  dsimp [P_152]
  intro h
  obtain ⟨a, ha0, hasq⟩ := exists_sq_eq_zero_of_upperMatrixUnits hE
  exact ha0 ((h a).symm.trans hasq)

/-- `PROP_000036`: with `a = E₀₁`, `b = E₂₃`, `c = E₁₂` one has `a b c = 0` but
`a c b = E₀₁ E₁₂ E₂₃ = E₀₃ ≠ 0`. -/
theorem not_P_36_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_36 R := by
  dsimp [P_36]
  intro h
  have hab : E 0 1 * E 2 3 = 0 := by
    rw [hE.mul_eq 0 1 2 3 (by omega) (by omega), ite_eq_right (by omega)]
  have key := h (E 0 1) (E 2 3) (E 1 2) (by rw [hab, zero_mul])
  have hprod : E 0 1 * E 1 2 * E 2 3 = E 0 3 := by
    rw [hE.mul_eq 0 1 1 2 (by omega) (by omega), ite_eq_left rfl,
      hE.mul_eq 0 2 2 3 (by omega) (by omega), ite_eq_left rfl]
  rw [key] at hprod
  exact hE.ne_zero 0 3 (by omega) hprod.symm

/-- `PROP_000043`: the `E_{0,n+1}` are pairwise distinct, so `R` is infinite.  Distinctness comes
straight from the relations — multiplying `E_{0,n+1} = E_{0,m+1}` on the right by `E_{n+1,n+2}`
gives `E_{0,n+2} = 0` when `m ≠ n`. -/
theorem infinite_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : Infinite R := by
  refine Infinite.of_injective (fun n : ℕ => E 0 (n + 1)) fun n m h => ?_
  by_contra hnm
  have h1 : E 0 (n + 1) * E (n + 1) (n + 2) = E 0 (n + 2) := by
    rw [hE.mul_eq 0 (n + 1) (n + 1) (n + 2) (by omega) (by omega), ite_eq_left rfl]
  have h2 : E 0 (m + 1) * E (n + 1) (n + 2) = 0 := by
    rw [hE.mul_eq 0 (m + 1) (n + 1) (n + 2) (by omega) (by omega), ite_eq_right (by omega)]
  rw [show E 0 (n + 1) = E 0 (m + 1) from h, h2] at h1
  exact hE.ne_zero 0 (n + 2) (by omega) h1.symm

theorem not_P_43_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_43 R := by
  have := infinite_of_upperMatrixUnits hE
  dsimp [P_43]
  exact not_finite_iff_infinite.mpr this

open Polynomial in
/-- `PROP_000155`: DART's recorded Armendariz witness `f = E₀₂ + E₀₁ x`, `g = -E₁₃ + E₂₃ x`.
Then `f g = 0` while `f.coeff 0 * g.coeff 1 = E₀₂ E₂₃ = E₀₃ ≠ 0`.  Unlike
`not_P_155_of_matrixUnits` below this needs no diagonal units, so it applies to an upper
triangular ring. -/
theorem not_P_155_of_upperMatrixUnits (hE : UpperMatrixUnits R E) : ¬ P_155 R := by
  dsimp [P_155]
  intro h
  have hac : E 0 2 * E 1 3 = 0 := by
    rw [hE.mul_eq 0 2 1 3 (by omega) (by omega), ite_eq_right (by omega)]
  have h11 : E 0 1 * E 2 3 = 0 := by
    rw [hE.mul_eq 0 1 2 3 (by omega) (by omega), ite_eq_right (by omega)]
  have hl : E 0 2 * E 2 3 = E 0 3 := by
    rw [hE.mul_eq 0 2 2 3 (by omega) (by omega), ite_eq_left rfl]
  have hr : E 0 1 * E 1 3 = E 0 3 := by
    rw [hE.mul_eq 0 1 1 3 (by omega) (by omega), ite_eq_left rfl]
  set a₀ : R := E 0 2 with ha₀
  set a₁ : R := E 0 1 with ha₁
  set b₀ : R := -E 1 3 with hb₀
  set b₁ : R := E 2 3 with hb₁
  have e00 : a₀ * b₀ = 0 := by rw [hb₀, mul_neg, hac, neg_zero]
  have e11 : a₁ * b₁ = 0 := h11
  have e01 : a₀ * b₁ + a₁ * b₀ = 0 := by rw [hb₀, mul_neg, hl, hr, add_neg_cancel]
  have expand : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁)
      = monomial 0 (a₀ * b₀) + monomial 1 (a₀ * b₁ + a₁ * b₀) + monomial 2 (a₁ * b₁) := by
    rw [add_mul, mul_add, mul_add, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, monomial_mul_monomial, (monomial 1).map_add]
    norm_num
    abel
  have hfg : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁) = 0 := by
    rw [expand, e00, e11, e01]
    simp
  have key := h _ _ hfg 0 1
  rw [coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial] at key
  norm_num at key
  rw [hb₁, hl] at key
  exact hE.ne_zero 0 3 (by omega) key

open Polynomial in
/-- **A ring containing a copy of `M₂(k)` is not Armendariz** (`PROP_000155`).  DART's recorded
witness, cut down to two indices: `f = E₀₀ + E₀₁ x`, `g = E₁₁ − E₀₁ x`.  Then `f g = 0` while
`f.coeff 0 * g.coeff 1 = −E₀₀ E₀₁ = −E₀₁ ≠ 0`. -/
theorem not_P_155_of_matrixUnits (E : ℕ → ℕ → R)
    (hmul : ∀ i j k l : ℕ, E i j * E k l = if j = k then E i l else 0)
    (hne : E 0 1 ≠ 0) : ¬ P_155 R := by
  dsimp [P_155]
  intro h
  have h00 : E 0 0 * E 1 1 = 0 := by rw [hmul, ite_eq_right (by omega)]
  have h01 : E 0 0 * E 0 1 = E 0 1 := by rw [hmul, ite_eq_left rfl]
  have h10 : E 0 1 * E 1 1 = E 0 1 := by rw [hmul, ite_eq_left rfl]
  have h11 : E 0 1 * E 0 1 = 0 := by rw [hmul, ite_eq_right (by omega)]
  set a₀ : R := E 0 0 with ha₀
  set a₁ : R := E 0 1 with ha₁
  set b₀ : R := E 1 1 with hb₀
  set b₁ : R := -E 0 1 with hb₁
  have e00 : a₀ * b₀ = 0 := h00
  have e11 : a₁ * b₁ = 0 := by rw [hb₁, mul_neg, h11, neg_zero]
  have e01 : a₀ * b₁ + a₁ * b₀ = 0 := by rw [hb₁, mul_neg, h01, h10, neg_add_cancel]
  have expand : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁)
      = monomial 0 (a₀ * b₀) + monomial 1 (a₀ * b₁ + a₁ * b₀) + monomial 2 (a₁ * b₁) := by
    rw [add_mul, mul_add, mul_add, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, monomial_mul_monomial, (monomial 1).map_add]
    norm_num
    abel
  have hfg : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁) = 0 := by
    rw [expand, e00, e11, e01]
    simp
  have key := h _ _ hfg 0 1
  rw [coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial] at key
  norm_num at key
  rw [hb₁, mul_neg, h01, neg_eq_zero] at key
  exact hne key

end AbstractMatrixUnits

end DartLean
