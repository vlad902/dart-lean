module

public import DartLean.Slop.Rings.R_223.Def
public import DartLean.Slop.Rings.R_222.Entries

@[expose] public section

namespace DartLean

open EndFinsupp PowerSeries MatrixUnits R_222

/-! # `R_223 = R_222⟦X⟧` as upper triangular matrices over `ℚ⟦X⟧`

Entries of `R_222` are read with `R_222.e x i j` (`R_222/Entries.lean`).  An element `t` of
`R_223 = R_222⟦X⟧` is read as the upper triangular matrix over `ℚ⟦X⟧` with entries
`R_223.ent t i j = ∑ₙ e (tₙ) i j Xⁿ`.  Products are the matrix products (`ent_mul`: a finite sum
over `k ≤ j`), and `t` is determined by its entries (`ent_ext`). -/

namespace R_223

/-! ### Entries of `R_223` -/

/-- The `(i, j)` entry of `t ∈ R_223`, a power series over `ℚ`. -/
noncomputable def ent (t : R_223) (i j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => e (coeff (R := R_222) n t) i j

theorem coeff_ent (t : R_223) (i j n : ℕ) :
    coeff n (ent t i j) = e (coeff (R := R_222) n t) i j := by
  simp [ent]

theorem ent_ext {t u : R_223} (h : ∀ i j, ent t i j = ent u i j) : t = u := by
  refine PowerSeries.ext fun n => ext222 fun i j => ?_
  have := congrArg (coeff n) (h i j)
  rwa [coeff_ent, coeff_ent] at this

theorem ent_eq_zero_of_lt (t : R_223) {i j : ℕ} (h : j < i) : ent t i j = 0 := by
  ext n; rw [coeff_ent, e_eq_zero_of_lt _ h, map_zero]

theorem ent_add (t u : R_223) (i j : ℕ) : ent (t + u) i j = ent t i j + ent u i j := by
  ext n
  rw [map_add, coeff_ent, coeff_ent, coeff_ent]
  exact e_add _ _ i j

theorem ent_zero (i j : ℕ) : ent 0 i j = 0 := by
  ext n; rw [coeff_ent]; exact e_zero i j

theorem ent_neg (t : R_223) (i j : ℕ) : ent (-t) i j = -ent t i j := by
  ext n
  rw [map_neg, coeff_ent, coeff_ent]
  exact e_neg _ i j

theorem ent_sub (t u : R_223) (i j : ℕ) : ent (t - u) i j = ent t i j - ent u i j := by
  rw [sub_eq_add_neg, ent_add, ent_neg, ← sub_eq_add_neg]

theorem ent_one (i j : ℕ) : ent 1 i j = if i = j then 1 else 0 := by
  ext n
  rw [coeff_ent]
  change e (coeff (R := R_222) n 1) i j = _
  rw [coeff_one]
  split_ifs with h1 h2 h2
  · subst h1; rw [e_one, ite_eq_left h2, coeff_zero_eq_constantCoeff_apply, map_one]
  · rw [e_one, ite_eq_right h2, map_zero]
  · rw [e_zero, coeff_one, ite_eq_right h1]
  · rw [e_zero, map_zero]

theorem coeff_mul' (t u : R_223) (n : ℕ) :
    coeff (R := R_222) n (t * u) =
      ∑ p ∈ Finset.antidiagonal n, coeff (R := R_222) p.1 t * coeff (R := R_222) p.2 u :=
  PowerSeries.coeff_mul n (show R_222⟦X⟧ from t) u

theorem ent_mul (t u : R_223) (i j : ℕ) :
    ent (t * u) i j = ∑ k ∈ Finset.range (j + 1), ent t i k * ent u k j := by
  ext n
  rw [coeff_ent, map_sum, coeff_mul', e_sum]
  simp_rw [e_mul, coeff_mul, coeff_ent]
  rw [Finset.sum_comm]

theorem ent_C (x : R_222) (i j : ℕ) : ent (C x) i j = C (e x i j) := by
  ext n
  rw [coeff_ent, coeff_C, coeff_C]
  split_ifs <;> simp [e_zero]

/-- The variable `X ∈ R_223`. -/
noncomputable def Xt : R_223 := (PowerSeries.X : R_222⟦X⟧)

theorem Xt_mul_eq (t : R_223) : Xt * t = (PowerSeries.X * show R_222⟦X⟧ from t : R_222⟦X⟧) := rfl

theorem ent_X_mul (t : R_223) (i j : ℕ) : ent (Xt * t) i j = X * ent t i j := by
  ext n
  rw [coeff_ent, Xt_mul_eq]
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_X_mul, e_zero]
  | succ n => rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_ent]

theorem ent_mk (f : ℕ → R_222) (i j : ℕ) :
    ent (PowerSeries.mk f) i j = PowerSeries.mk fun n => e (f n) i j := by
  ext n; rw [coeff_ent, coeff_mk, coeff_mk]

/-- The element of `R_223` with a single nonzero entry `p` at `(i, j)`, `i ≤ j`. -/
noncomputable def sE (i j : ℕ) (p : ℚ⟦X⟧) : R_223 :=
  PowerSeries.mk fun n => coeff n p • E i j

theorem ent_sE {i j : ℕ} (h : i ≤ j) (p : ℚ⟦X⟧) (k l : ℕ) :
    ent (sE i j p) k l = if k = i ∧ l = j then p else 0 := by
  ext n
  rw [sE, coeff_ent, coeff_mk, e_smul, e_E h]
  split_ifs <;> simp

end R_223

end DartLean
