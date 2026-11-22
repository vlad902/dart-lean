module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Smoothness of `x ^ q * expNegInvGlue x`

For a real exponent `q ≥ 0`, the function `x ↦ x ^ q * expNegInvGlue x` (which is
`x ^ q · exp (-1/x)` for `x > 0` and `0` for `x ≤ 0`) is `C^∞` on `ℝ`.  The proof follows
Mathlib's proof of `expNegInvGlue.contDiff`: the family `g_p(x) = x ^ q · p(x⁻¹) · expNegInvGlue x`
(`p ∈ ℝ[X]`) is closed under differentiation, `g_p' = g_{q X p + X² (p - p')}`, and each `g_p`
is continuous. -/

open scoped Topology
open Polynomial Real Filter Set Function

namespace DartLean

namespace R_155.PowExpNegInvGlue

/-- `g_p(x) = x ^ q · p(x⁻¹) · expNegInvGlue x`. -/
noncomputable def g (q : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ := x ^ q * (p.eval x⁻¹ * expNegInvGlue x)

theorem g_of_nonpos (q : ℝ) (p : ℝ[X]) {x : ℝ} (hx : x ≤ 0) : g q p x = 0 := by
  simp [g, expNegInvGlue.zero_of_nonpos hx]

theorem tendsto_g {q : ℝ} (hq : 0 ≤ q) (p : ℝ[X]) : Tendsto (g q p) (𝓝 0) (𝓝 0) := by
  have h := expNegInvGlue.tendsto_polynomial_inv_mul_zero p
  refine squeeze_zero_norm' ?_ (by simpa using h.norm)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [g, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |x ^ q| ≤ 1 :=
    (Real.abs_rpow_le_abs_rpow x q).trans
      (Real.rpow_le_one (abs_nonneg x) (by simpa using hx.le) hq)
  calc |x ^ q| * |p.eval x⁻¹ * expNegInvGlue x| ≤ 1 * |p.eval x⁻¹ * expNegInvGlue x| := by
        gcongr
    _ = _ := by rw [one_mul, abs_mul]

theorem hasDerivAt_g {q : ℝ} (hq : 0 ≤ q) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (g q p) (g q (C q * X * p + X ^ 2 * (p - derivative (R := ℝ) p)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [g_of_nonpos _ _ hx.le]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [g_of_nonpos _ _ hy.le]
  · rw [g_of_nonpos _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_g hq (p * X)).mono_left inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    rw [slope_def_field, g_of_nonpos _ _ le_rfl, sub_zero, sub_zero]
    simp only [g, eval_mul, eval_X]
    field_simp
  · have h1 : HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x
    convert h1.mul h2 using 1
    · rfl
    rw [Real.rpow_sub_one hx.ne', g]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
    field_simp

theorem differentiable_g {q : ℝ} (hq : 0 ≤ q) (p : ℝ[X]) : Differentiable ℝ (g q p) :=
  fun x => (hasDerivAt_g hq p x).differentiableAt

theorem contDiff_g {q : ℝ} (hq : 0 ≤ q) {n : ℕ∞} (p : ℝ[X]) : ContDiff ℝ n (g q p) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (differentiable_g hq p).continuous
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨differentiable_g hq _, by simp, ?_⟩
    convert ihm (C q * X * p + X ^ 2 * (p - derivative (R := ℝ) p)) using 1
    funext x
    exact (hasDerivAt_g hq p x).deriv

end R_155.PowExpNegInvGlue

/-- **`x ^ q · exp (-1/x)` (glued with `0` on `x ≤ 0`) is smooth** for every real `q ≥ 0`. -/
theorem contDiff_rpow_mul_expNegInvGlue {q : ℝ} (hq : 0 ≤ q) {n : ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => x ^ q * expNegInvGlue x) := by
  convert R_155.PowExpNegInvGlue.contDiff_g hq (n := n) 1 using 1
  funext x
  simp [R_155.PowExpNegInvGlue.g]

end DartLean
