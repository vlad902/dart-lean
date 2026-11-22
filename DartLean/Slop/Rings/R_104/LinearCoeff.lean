module

public import DartLean.Slop.Rings.R_104.Def
public import TauCeti.RingTheory.MvPowerSeries.Basic

@[expose] public section

namespace DartLean

namespace R_104

open MvPowerSeries

/-! # Degree-one coefficients in `ℚ[[X, Y]]`, and the coordinate-`0` evaluation of `R_104`

Two elementary linear-algebra facts used to refute ideal-lattice properties of
`R_104 = ∏_{i∈ℕ} ℚ[[X, Y]]`: in `S = ℚ[[X₀, X₁]]`, the coefficient of `X_j` in `c · X_k` is
the constant term of `c` if `j = k` and `0` otherwise. -/

/-- The factor ring `ℚ[[X₀, X₁]]`. -/
abbrev S : Type := MvPowerSeries (Fin 2) ℚ

/-- The coefficient of `X_k` in `c · X_k` is the constant term of `c`. -/
theorem coeff_mul_X_self (c : S) (k : Fin 2) :
    coeff (Finsupp.single k 1) (c * X k) = constantCoeff c := by
  rw [X_def, coeff_mul_monomial]
  simp

/-- The coefficient of `X_j` in `c · X_k` vanishes for `j ≠ k`. -/
theorem coeff_mul_X_ne (c : S) {j k : Fin 2} (h : j ≠ k) :
    coeff (Finsupp.single j 1) (c * X k) = 0 := by
  rw [X_def, coeff_mul_monomial, ite_eq_right_iff]
  intro hle
  simp [Finsupp.single_le_iff, h] at hle

theorem coeff_X_self (k : Fin 2) : coeff (Finsupp.single k 1) (X k : S) = 1 := by
  have := coeff_mul_X_self (1 : S) k
  rwa [one_mul, map_one] at this

theorem coeff_X_ne {j k : Fin 2} (h : j ≠ k) : coeff (Finsupp.single j 1) (X k : S) = 0 := by
  have := coeff_mul_X_ne (1 : S) h
  rwa [one_mul] at this

/-- Evaluation of `R_104` at the coordinate `0`. -/
noncomputable def ev0 : R_104 →+* S := Pi.evalRingHom (fun _ : ℕ => S) 0

/-- The constant `X_k` in every coordinate. -/
noncomputable def cX (k : Fin 2) : R_104 := fun _ => (X k : S)

@[simp] theorem ev0_cX (k : Fin 2) : ev0 (cX k) = X k := rfl

theorem cX_mul_cancel {r r' : R_104} (k : Fin 2) (h : r * cX k = r' * cX k) : r = r' := by
  funext i
  have hi : r i * X k = r' i * X k := congrFun h i
  exact mul_right_cancel₀ (MvPowerSeries.X_ne_zero k) hi

end R_104

end DartLean
