module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! # Smoothness of `h(x⁻¹) · expNegInvGlue x` for `h` with bounded derivatives

If `h : ℝ → ℝ` is `C^∞` and every derivative of `h` is bounded on `ℝ`, then
`x ↦ h(x⁻¹) · expNegInvGlue x` (that is, `h(1/x) e^{-1/x}` for `x > 0`, and `0` for `x ≤ 0`) is
`C^∞` on `ℝ` (`contDiff_comp_inv_mul`).  This is how oscillating functions such as `sin(1/x)`
or plateau functions of `1/x` become smooth (and flat) at `0` after multiplication by the flat
weight `expNegInvGlue`.

The proof follows Mathlib's `expNegInvGlue.contDiff`: the family
`F_{p,i}(x) = p(x⁻¹) · h⁽ⁱ⁾(x⁻¹) · expNegInvGlue x` (`p ∈ ℝ[X]`) tends to `0` at `0` and satisfies
`F_{p,i}' = F_{X²(p - p'), i} - F_{X² p, i+1}`, so induction on the order gives smoothness. -/

open scoped Topology ContDiff
open Polynomial Real Filter Set Function

namespace DartLean

namespace R_155

variable {h : ℝ → ℝ}

/-- `F_{p,i}(x) = p(x⁻¹) · h⁽ⁱ⁾(x⁻¹) · expNegInvGlue x`. -/
noncomputable def F (h : ℝ → ℝ) (p : ℝ[X]) (i : ℕ) (x : ℝ) : ℝ :=
  p.eval x⁻¹ * iteratedDeriv i h x⁻¹ * expNegInvGlue x

theorem F_of_nonpos (p : ℝ[X]) (i : ℕ) {x : ℝ} (hx : x ≤ 0) : F h p i x = 0 := by
  simp [F, expNegInvGlue.zero_of_nonpos hx]

theorem tendsto_F (hb : ∀ i, ∃ C, ∀ σ, |iteratedDeriv i h σ| ≤ C) (p : ℝ[X]) (i : ℕ) :
    Tendsto (F h p i) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb i
  have h0 := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm.mul_const C
  rw [norm_zero, zero_mul] at h0
  refine squeeze_zero_norm (fun x ↦ ?_) h0
  rw [F, mul_right_comm, norm_mul, Real.norm_eq_abs (iteratedDeriv i h x⁻¹)]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem hasDerivAt_F (hh : ContDiff ℝ ∞ h) (hb : ∀ i, ∃ C, ∀ σ, |iteratedDeriv i h σ| ≤ C)
    (p : ℝ[X]) (i : ℕ) (x : ℝ) :
    HasDerivAt (F h p i)
      (F h (X ^ 2 * (p - derivative (R := ℝ) p)) i x - F h (X ^ 2 * p) (i + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [F_of_nonpos _ _ hx.le, F_of_nonpos _ _ hx.le, sub_zero]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact F_of_nonpos _ _ hy.le
  · rw [F_of_nonpos _ _ le_rfl, F_of_nonpos _ _ le_rfl, sub_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_F hb (p * X) i).mono_left inf_le_left).congr fun y ↦ ?_
    simp only [F, slope_def_field, sub_zero, expNegInvGlue.zero, mul_zero, eval_mul, eval_X]
    ring
  · have hd : HasDerivAt (iteratedDeriv i h) (iteratedDeriv (i + 1) h x⁻¹) x⁻¹ := by
      rw [iteratedDeriv_succ]
      exact ((hh.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _))
        x⁻¹).hasDerivAt
    have := (((p.hasDerivAt x⁻¹).mul hd).mul (hasDerivAt_neg x⁻¹).exp).comp x
      (hasDerivAt_inv hx.ne')
    convert this.congr_of_eventuallyEq ?_ using 1
    · simp only [F, expNegInvGlue, hx.not_ge, ite_false, eval_mul, eval_pow, eval_X, eval_sub,
        Pi.mul_apply]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [F, expNegInvGlue, hy.not_ge]

/-- **`x ↦ h(x⁻¹) · expNegInvGlue x` is `C^∞`** when `h` is `C^∞` with bounded derivatives. -/
theorem contDiff_F (hh : ContDiff ℝ ∞ h) (hb : ∀ i, ∃ C, ∀ σ, |iteratedDeriv i h σ| ≤ C)
    (p : ℝ[X]) (i : ℕ) : ContDiff ℝ ∞ (F h p i) := by
  refine contDiff_infty.2 fun m ↦ ?_
  induction m generalizing p i with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_F hh hb p i x).continuousAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_F hh hb p i x).differentiableAt,
      by simp, ?_⟩
    have : deriv (F h p i) = fun x ↦
        F h (X ^ 2 * (p - derivative (R := ℝ) p)) i x - F h (X ^ 2 * p) (i + 1) x :=
      funext fun x ↦ (hasDerivAt_F hh hb p i x).deriv
    rw [this]
    exact (ihm _ _).sub (ihm _ _)

/-- **`x ↦ h(x⁻¹) · expNegInvGlue x` is `C^∞`.** -/
theorem contDiff_comp_inv_mul (hh : ContDiff ℝ ∞ h)
    (hb : ∀ i, ∃ C, ∀ σ, |iteratedDeriv i h σ| ≤ C) :
    ContDiff ℝ ∞ fun x ↦ h x⁻¹ * expNegInvGlue x := by
  convert contDiff_F hh hb 1 0 using 1
  funext x
  simp [F]

/-- `σ ↦ cos (a σ)` has bounded derivatives. -/
theorem bdd_iteratedDeriv_cos_mul (a : ℝ) :
    ∀ i, ∃ C, ∀ σ, |iteratedDeriv i (fun σ ↦ Real.cos (a * σ)) σ| ≤ C := by
  intro i
  refine ⟨|a| ^ i, fun σ ↦ ?_⟩
  rw [iteratedDeriv_comp_const_mul Real.contDiff_cos a, abs_mul, abs_pow]
  refine mul_le_of_le_one_right (by positivity) ?_
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact Real.abs_cos_le_one _
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact Real.abs_sin_le_one _

end R_155

end DartLean
