module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace DartLean

/-! # The Weierstrass elementary factors `E_p`

The building blocks of the Weierstrass factorization theorem: the entire functions

`E p w = (1 - w) * exp (∑_{k=1}^{p} w^k / k)`,

whose only zero is a simple zero at `w = 1`, and which are uniformly close to `1` on
`‖w‖ ≤ 1/2` — quantitatively `‖E p w - 1‖ ≤ 4 * ‖w‖^(p+1)`.

The estimate is obtained from Mathlib's bound on the remainder of the Taylor series of the
complex logarithm (`Complex.norm_log_one_sub_inv_add_logTaylor_neg_le`): the partial sum
`∑_{k=1}^{p} w^k/k` is exactly `- Complex.logTaylor (p+1) (-w)`, so on `‖w‖ ≤ 1/2` the exponent
of `E p w = exp (log (1 - w) + ∑_{k=1}^p w^k/k)` has norm at most `2 * ‖w‖^(p+1) ≤ 1`, and
`Complex.norm_exp_sub_one_le` finishes.
-/

/-- The truncated logarithm series `∑_{k=1}^{p} w^k / k` appearing in the Weierstrass factor. -/
noncomputable def weierstrassSum (p : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1)

/-- The Weierstrass elementary factor `E p w = (1 - w) * exp (∑_{k=1}^{p} w^k / k)`. -/
noncomputable def weierstrassFactor (p : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (∑ k ∈ Finset.range p, w ^ (k + 1) / (k + 1))

theorem weierstrassFactor_eq_mul_exp (p : ℕ) (w : ℂ) :
    weierstrassFactor p w = (1 - w) * Complex.exp (weierstrassSum p w) := rfl

@[simp]
theorem weierstrassSum_zero (w : ℂ) : weierstrassSum 0 w = 0 := by simp [weierstrassSum]

/-! ### Zeros -/

@[simp]
theorem weierstrassFactor_eq_zero_iff {p : ℕ} {w : ℂ} : weierstrassFactor p w = 0 ↔ w = 1 := by
  rw [weierstrassFactor_eq_mul_exp, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _),
    sub_eq_zero, eq_comm]

theorem weierstrassFactor_ne_zero_of_ne_one {p : ℕ} {w : ℂ} (hw : w ≠ 1) :
    weierstrassFactor p w ≠ 0 := fun h => hw (weierstrassFactor_eq_zero_iff.mp h)

@[simp]
theorem weierstrassFactor_one (p : ℕ) : weierstrassFactor p 1 = 0 := by
  simp

/-! ### Regularity -/

theorem differentiable_weierstrassSum (p : ℕ) : Differentiable ℂ (weierstrassSum p) := by
  unfold weierstrassSum
  exact Differentiable.fun_sum fun k _ => by fun_prop

theorem differentiable_weierstrassFactor (p : ℕ) : Differentiable ℂ (weierstrassFactor p) := by
  simp only [funext fun w => weierstrassFactor_eq_mul_exp p w]
  exact (differentiable_const 1 |>.sub differentiable_id).mul
    (Complex.differentiable_exp.comp (differentiable_weierstrassSum p))

theorem analyticAt_weierstrassFactor (p : ℕ) (w : ℂ) : AnalyticAt ℂ (weierstrassFactor p) w :=
  (differentiable_weierstrassFactor p).analyticAt w

theorem analyticAt_weierstrassSum (p : ℕ) (w : ℂ) : AnalyticAt ℂ (weierstrassSum p) w :=
  (differentiable_weierstrassSum p).analyticAt w

/-! ### The key estimate -/

/-- The truncated logarithm series is exactly (minus) Mathlib's `Complex.logTaylor` evaluated
at `-w`. -/
theorem logTaylor_neg_eq (p : ℕ) (w : ℂ) :
    Complex.logTaylor (p + 1) (-w) = - weierstrassSum p w := by
  rw [Complex.logTaylor, weierstrassSum, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, div_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((-1 : ℂ)) ^ (i + 1 + 1) * ((-1 : ℂ)) ^ (i + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨i + 1, by ring⟩
  rw [neg_pow w (i + 1), ← mul_assoc, h]
  push_cast
  ring

/-- With `‖w‖ < 1`, the exponent `log (1 - w) + ∑_{k=1}^{p} w^k/k` obeys Mathlib's Taylor
remainder bound. -/
theorem norm_log_one_sub_add_weierstrassSum_le (p : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 - w) + weierstrassSum p w‖ ≤ ‖w‖ ^ (p + 1) * (1 - ‖w‖)⁻¹ / (p + 1) := by
  have h := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le p hw
  rw [logTaylor_neg_eq] at h
  have hslit : (1 : ℂ) - w ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw)
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)] at h
  calc ‖Complex.log (1 - w) + weierstrassSum p w‖
      = ‖-Complex.log (1 - w) + -weierstrassSum p w‖ := by
        rw [← norm_neg]; ring_nf
    _ ≤ _ := h

/-- The exponent of the Weierstrass factor is small on `‖w‖ ≤ 1/2`. -/
theorem norm_log_one_sub_add_weierstrassSum_le_two (p : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w) + weierstrassSum p w‖ ≤ 2 * ‖w‖ ^ (p + 1) := by
  have h0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have h := norm_log_one_sub_add_weierstrassSum_le p (w := w) (by linarith)
  refine h.trans ?_
  have hpos : (0 : ℝ) < 1 - ‖w‖ := by linarith
  have hb : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hpos]; linarith
  have hpow : (0 : ℝ) ≤ ‖w‖ ^ (p + 1) := by positivity
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hb hpow, mul_nonneg hpow hp]

/-- `‖w‖ ≤ 1/2` forces `‖w‖^(p+1) ≤ 1/2`. -/
theorem norm_pow_succ_le_half {p : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖w‖ ^ (p + 1) ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hp : ‖w‖ ^ p ≤ 1 := pow_le_one₀ h0 (by linarith)
  calc ‖w‖ ^ (p + 1) = ‖w‖ ^ p * ‖w‖ := pow_succ ..
    _ ≤ 1 * (1 / 2) := by
        exact mul_le_mul hp hw h0 zero_le_one
    _ = 1 / 2 := by norm_num

/-- On `‖w‖ ≤ 1/2` the Weierstrass factor is `exp` of a small quantity. -/
theorem weierstrassFactor_eq_exp (p : ℕ) {w : ℂ} (hw : w ≠ 1) :
    weierstrassFactor p w = Complex.exp (Complex.log (1 - w) + weierstrassSum p w) := by
  rw [Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr (Ne.symm hw)),
    weierstrassFactor_eq_mul_exp]

/-- **The key estimate.** On the disc `‖w‖ ≤ 1/2` the Weierstrass factor differs from `1` by at
most `4 * ‖w‖^(p+1)`. -/
theorem norm_weierstrassFactor_sub_one_le (p : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖weierstrassFactor p w - 1‖ ≤ 4 * ‖w‖ ^ (p + 1) := by
  have hne : w ≠ 1 := by
    rintro rfl; rw [norm_one] at hw; linarith
  have h1 : ‖Complex.log (1 - w) + weierstrassSum p w‖ ≤ 2 * ‖w‖ ^ (p + 1) :=
    norm_log_one_sub_add_weierstrassSum_le_two p hw
  have h2 : ‖w‖ ^ (p + 1) ≤ 1 / 2 := norm_pow_succ_le_half hw
  have hle : ‖Complex.log (1 - w) + weierstrassSum p w‖ ≤ 1 := by linarith
  rw [weierstrassFactor_eq_exp p hne]
  exact (Complex.norm_exp_sub_one_le hle).trans (by linarith)

/-- **The power version of the key estimate**, which is what an infinite product needs: for
`‖w‖ ≤ 1/2` and `m * ‖w‖^(p+1) ≤ 1/2`,
`‖(E p w)^m - 1‖ ≤ 4 * m * ‖w‖^(p+1)`. -/
theorem norm_weierstrassFactor_pow_sub_one_le (p m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2)
    (hm : (m : ℝ) * ‖w‖ ^ (p + 1) ≤ 1 / 2) :
    ‖weierstrassFactor p w ^ m - 1‖ ≤ 4 * m * ‖w‖ ^ (p + 1) := by
  have hne : w ≠ 1 := by
    rintro rfl; rw [norm_one] at hw; linarith
  have h1 : ‖Complex.log (1 - w) + weierstrassSum p w‖ ≤ 2 * ‖w‖ ^ (p + 1) :=
    norm_log_one_sub_add_weierstrassSum_le_two p hw
  have hnorm : ‖(m : ℂ) * (Complex.log (1 - w) + weierstrassSum p w)‖
      ≤ 2 * m * ‖w‖ ^ (p + 1) := by
    rw [norm_mul, Complex.norm_natCast]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left h1 hm0]
  have hle : ‖(m : ℂ) * (Complex.log (1 - w) + weierstrassSum p w)‖ ≤ 1 := by linarith
  rw [weierstrassFactor_eq_exp p hne, ← Complex.exp_natCast_mul]
  exact (Complex.norm_exp_sub_one_le hle).trans (by linarith)

/-! ### Order of vanishing -/

/-- `E p` has a simple zero at `1`. -/
theorem analyticOrderAt_weierstrassFactor (p : ℕ) :
    analyticOrderAt (weierstrassFactor p) 1 = 1 := by
  rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) by norm_num,
    (analyticAt_weierstrassFactor p 1).analyticOrderAt_eq_natCast]
  refine ⟨fun w => -Complex.exp (weierstrassSum p w), ?_, ?_, ?_⟩
  · exact (Complex.differentiable_exp.comp (differentiable_weierstrassSum p)).neg.analyticAt 1
  · simp [Complex.exp_ne_zero]
  · filter_upwards with w
    rw [weierstrassFactor_eq_mul_exp]
    simp only [pow_one, smul_eq_mul]
    ring

/-- The scaled-and-powered Weierstrass factor `w ↦ (E p (w/c))^m` has a zero of order exactly
`m` at `c ≠ 0`.  This is the form the Weierstrass product uses to read off multiplicities. -/
theorem analyticOrderAt_weierstrassFactor_div_pow (p m : ℕ) {c : ℂ} (hc : c ≠ 0) :
    analyticOrderAt (fun w => weierstrassFactor p (w / c) ^ m) c = m := by
  have hdiv : Differentiable ℂ fun w : ℂ => w / c := by fun_prop
  have hg : Differentiable ℂ fun w : ℂ =>
      (-c⁻¹) ^ m * Complex.exp (weierstrassSum p (w / c)) ^ m :=
    (((Complex.differentiable_exp.comp
      ((differentiable_weierstrassSum p).comp hdiv)).pow m).const_mul _)
  have hf : AnalyticAt ℂ (fun w => weierstrassFactor p (w / c) ^ m) c :=
    ((((differentiable_weierstrassFactor p).comp hdiv)).pow m).analyticAt c
  rw [hf.analyticOrderAt_eq_natCast]
  refine ⟨fun w => (-c⁻¹) ^ m * Complex.exp (weierstrassSum p (w / c)) ^ m, hg.analyticAt c, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hc)))
      (pow_ne_zero _ (Complex.exp_ne_zero _))
  · filter_upwards with w
    rw [weierstrassFactor_eq_mul_exp, mul_pow, smul_eq_mul]
    have h : (1 : ℂ) - w / c = -c⁻¹ * (w - c) := by
      field_simp
      ring
    rw [h, mul_pow]
    ring

/-- The scaled Weierstrass factor `w ↦ E p (w/c)` has a simple zero at `c ≠ 0`. -/
theorem analyticOrderAt_weierstrassFactor_div (p : ℕ) {c : ℂ} (hc : c ≠ 0) :
    analyticOrderAt (fun w => weierstrassFactor p (w / c)) c = 1 := by
  simpa using analyticOrderAt_weierstrassFactor_div_pow p 1 hc

end DartLean
