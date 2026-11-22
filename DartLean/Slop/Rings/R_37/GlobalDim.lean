module

public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# `R_37` (entire functions): `gl.dim ≥ 3` (ZFC)

Take `g(z) = sin (π z)`, a non-zero-divisor with simple zeros exactly at `ℤ`.

* **Division** (`dvd_of_vanish`): an entire `h` vanishing on the zeros of an entire `g` whose zeros
  are simple is divisible by `g` in `R_37` (near a zero `z₀`, `h / g = dslope h z₀ / dslope g z₀`).
* **Interpolation** (`F`): `F T = ∑_{n ∈ T} dslope g n · exp (z - n) / g'(n)` is entire (the terms
  are bounded by `C_R e^{-n}` on `|z| < R`, by the mean value theorem) and takes the value
  `χ_T(m)` at every integer `m`.

So the classes of the `F T` form a Boolean family of idempotents in `R_37 ⧸ (g) ≅ ∏_ℤ ℂ`, and
`gl.dim R_37 ≥ 3` by `three_le_globalDimension_of_family` (Osofsky's Theorem A at `ℵ₁` plus
Kaplansky's first change of rings).  The exact value `n + 2` (`2^ℵ₀ = ℵₙ`) depends on the
continuum.
-/

open Complex
open scoped Real

namespace DartLean

namespace R_37

/-! ### Division by a function with simple zeros -/

/-- **Division**: if `g, h` are entire and at every zero of `g`, `h` vanishes and `g' ≠ 0`, then
`h = g · k` with `k` entire. -/
theorem dvd_of_vanish {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (H : ∀ z, g z = 0 → h z = 0 ∧ deriv g z ≠ 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ z, h z = g z * k z := by
  classical
  let k : ℂ → ℂ := fun z ↦ if g z = 0 then deriv h z / deriv g z else h z / g z
  have hdsl : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ c, Differentiable ℂ (dslope f c) :=
    fun f hf c ↦ differentiableOn_univ.mp
      ((differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
  refine ⟨k, fun z₀ ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz₀ : g z₀ = 0
    · obtain ⟨hh0, hd⟩ := H z₀ hz₀
      have hcont : ContinuousAt (dslope g z₀) z₀ := (hdsl g hg z₀ z₀).continuousAt
      have hne : ∀ᶠ z in nhds z₀, dslope g z₀ z ≠ 0 :=
        hcont.eventually_ne (by rwa [dslope_same])
      have heq : (fun z ↦ dslope h z₀ z / dslope g z₀ z) =ᶠ[nhds z₀] k := by
        filter_upwards [hne] with z hz
        by_cases hzz : z = z₀
        · subst hzz
          simp [k, hz₀, dslope_same]
        · have hgz : g z ≠ 0 := by
            intro h0
            apply hz
            rw [dslope_of_ne _ hzz, slope_def_field, h0, hz₀, sub_zero, zero_div]
          simp only [k, hgz, ite_false]
          rw [dslope_of_ne _ hzz, dslope_of_ne _ hzz, slope_def_field, slope_def_field, hh0, hz₀,
            sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hzz)]
      exact (((hdsl h hh z₀) z₀).div ((hdsl g hg z₀) z₀) (by rwa [dslope_same])).congr_of_eventuallyEq
        heq.symm
    · have hne : ∀ᶠ z in nhds z₀, g z ≠ 0 := (hg z₀).continuousAt.eventually_ne hz₀
      have heq : (fun z ↦ h z / g z) =ᶠ[nhds z₀] k := by
        filter_upwards [hne] with z hz
        simp [k, hz]
      exact ((hh z₀).div (hg z₀) hz₀).congr_of_eventuallyEq heq.symm
  · by_cases hz : g z = 0
    · rw [hz, (H z hz).1, zero_mul]
    · simp only [k, hz, ite_false]
      field_simp

/-! ### `g(z) = sin (π z)` -/

/-- `g(z) = sin (z π)`. -/
noncomputable def g (z : ℂ) : ℂ := sin (z * π)

theorem hasDerivAt_g (z : ℂ) : HasDerivAt g (cos (z * π) * π) z := by
  have := (hasDerivAt_sin (z * π)).comp z ((hasDerivAt_id z).mul_const (π : ℂ))
  convert this using 1
  · rfl
  · ring

theorem g_differentiable : Differentiable ℂ g := fun z ↦ (hasDerivAt_g z).differentiableAt

theorem deriv_g (z : ℂ) : deriv g z = cos (z * π) * π := (hasDerivAt_g z).deriv

theorem g_eq_zero_iff {z : ℂ} : g z = 0 ↔ ∃ n : ℤ, z = n := by
  rw [g, sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

theorem norm_cos_int (n : ℤ) : ‖cos (n * π)‖ = 1 := by
  have h := sin_sq_add_cos_sq ((n : ℂ) * π)
  rw [sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at h
  have : ‖cos ((n : ℂ) * π)‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
  nlinarith [norm_nonneg (cos ((n : ℂ) * π))]

theorem norm_deriv_g_int (n : ℤ) : ‖deriv g n‖ = π := by
  rw [deriv_g, norm_mul, norm_cos_int, one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem g_simple (z : ℂ) (hz : g z = 0) : deriv g z ≠ 0 := by
  obtain ⟨n, rfl⟩ := g_eq_zero_iff.mp hz
  intro h0
  have := norm_deriv_g_int n
  rw [h0, norm_zero] at this
  exact Real.pi_ne_zero this.symm

theorem norm_cos_le (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; simp only [mul_re, neg_re, I_re, mul_zero, neg_im, I_im, mul_one, zero_sub,
      neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  linarith [norm_add_le (exp (w * I)) (exp (-w * I))]

/-- `‖dslope g n z‖ ≤ π e^{π |Im z|}`, by the mean value theorem on the strip `|Im w| ≤ |Im z|`. -/
theorem norm_dslope_g_le (n : ℤ) (z : ℂ) :
    ‖dslope g n z‖ ≤ π * Real.exp (π * |z.im|) := by
  set C := π * Real.exp (π * |z.im|)
  let s : Set ℂ := Complex.imLm ⁻¹' Set.Icc (-|z.im|) |z.im|
  have hs : Convex ℝ s := (convex_Icc _ _).linear_preimage _
  have hbound : ∀ w ∈ s, ‖deriv g w‖ ≤ C := by
    intro w hw
    have hw' : |w.im| ≤ |z.im| := abs_le.mpr hw
    rw [deriv_g, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ((norm_cos_le _).trans (Real.exp_le_exp.mpr ?_))
      Real.pi_pos.le
    have him : (w * (π : ℂ)).im = w.im * π := by simp
    rw [him, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  by_cases hzn : z = n
  · subst hzn
    rw [dslope_same]
    exact hbound _ (by simp [s, Complex.imLm])
  · rw [dslope_of_ne _ hzn, slope_def_field, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzn))]
    exact hs.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ g_differentiable w) hbound
      (by simp [s, Complex.imLm]) (by simp [s, Complex.imLm, abs_le.mp le_rfl]) |>.trans_eq
      (by ring)

/-! ### Interpolation -/

/-- The basis function `b n`: entire, `1` at `n`, `0` at the other integers. -/
noncomputable def b (n : ℕ) (z : ℂ) : ℂ := dslope g n z * exp (z - n) * (deriv g n)⁻¹

theorem b_differentiable (n : ℕ) : Differentiable ℂ (b n) := by
  have hd : Differentiable ℂ (dslope g n) := differentiableOn_univ.mp
    ((differentiableOn_dslope Filter.univ_mem).mpr g_differentiable.differentiableOn)
  exact (hd.mul ((differentiable_id.sub_const _).cexp)).mul_const _

theorem b_self (n : ℕ) : b n n = 1 := by
  have h := g_simple (n : ℂ) (g_eq_zero_iff.mpr ⟨n, by simp⟩)
  simp [b, dslope_same, h]

theorem b_int (n : ℕ) (m : ℤ) (hm : m ≠ n) : b n m = 0 := by
  have hne : (m : ℂ) ≠ (n : ℂ) := by exact_mod_cast hm
  rw [b, dslope_of_ne _ hne, slope_def_field, (g_eq_zero_iff.mpr ⟨m, rfl⟩),
    g_eq_zero_iff.mpr ⟨n, by simp⟩]
  simp

theorem norm_b_le (n : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    ‖b n z‖ ≤ Real.exp (π * R) * Real.exp R * Real.exp (-n) := by
  rw [b, norm_mul, norm_mul, norm_inv, show (deriv g (n : ℂ)) = deriv g ((n : ℤ) : ℂ) by simp,
    norm_deriv_g_int, norm_exp]
  have h1 := norm_dslope_g_le n z
  have hz' : |z.im| ≤ R := (abs_im_le_norm z).trans hz.le
  have hre : (z - n).re ≤ R + -n := by
    simp only [sub_re, natCast_re]
    linarith [(re_le_norm z), hz]
  have h2 : Real.exp (z - n).re ≤ Real.exp R * Real.exp (-n) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hre
  have h3 : π * Real.exp (π * |z.im|) ≤ π * Real.exp (π * R) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz' Real.pi_pos.le)) Real.pi_pos.le
  calc ‖dslope g n z‖ * Real.exp (z - n).re * π⁻¹
      ≤ (π * Real.exp (π * R)) * (Real.exp R * Real.exp (-n)) * π⁻¹ := by
        gcongr
        exact h1.trans h3
    _ = _ := by field_simp

/-- `F T = ∑_{n ∈ T} b n`. -/
noncomputable def F (T : Set ℕ) (z : ℂ) : ℂ := ∑' n, T.indicator (fun n ↦ b n z) n

theorem F_differentiable (T : Set ℕ) : Differentiable ℂ (F T) := by
  intro z₀
  set R := ‖z₀‖ + 1
  have hU : DifferentiableOn ℂ (F T) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ Real.exp (π * R) * Real.exp R * Real.exp (-n))
      (Real.summable_exp_neg_nat.mul_left _) (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · by_cases hn : n ∈ T
      · simpa [Set.indicator_of_mem hn] using (b_differentiable n).differentiableOn
      · simp [Set.indicator_of_notMem hn]
    · have hw' : ‖w‖ < R := by simpa using hw
      by_cases hn : n ∈ T
      · rw [Set.indicator_of_mem hn]; exact norm_b_le n hw'
      · rw [Set.indicator_of_notMem hn, norm_zero]; positivity
  exact hU.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

theorem F_int (T : Set ℕ) (m : ℤ) [Decidable (∃ n ∈ T, (n : ℤ) = m)] :
    F T m = if ∃ n ∈ T, (n : ℤ) = m then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨n, hn, rfl⟩ := h
    rw [F, tsum_eq_single n fun k hk ↦ ?_]
    · rw [Set.indicator_of_mem hn]; simpa using b_self n
    · by_cases hkT : k ∈ T
      · rw [Set.indicator_of_mem hkT]
        exact b_int k n fun h ↦ hk (by exact_mod_cast h.symm)
      · rw [Set.indicator_of_notMem hkT]
  · rw [F]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hkT : k ∈ T
    · rw [Set.indicator_of_mem hkT]
      exact b_int k m fun hk ↦ h ⟨k, hkT, hk.symm⟩
    · rw [Set.indicator_of_notMem hkT]

/-! ### The Boolean family in `R_37 ⧸ (g)` -/

/-- `g` as an element of `R_37`. -/
noncomputable def gE : R_37 := ⟨g, g_differentiable⟩

/-- `F T` as an element of `R_37`. -/
noncomputable def FE (T : Set ℕ) : R_37 := ⟨F T, F_differentiable T⟩

theorem mem_span_gE_of_vanish (h : R_37) (hv : ∀ m : ℤ, (h : ℂ → ℂ) m = 0) :
    h ∈ Ideal.span {gE} := by
  obtain ⟨k, hk, hhk⟩ := dvd_of_vanish g_differentiable (R_37.differentiable h) fun z hz ↦ by
    obtain ⟨m, rfl⟩ := g_eq_zero_iff.mp hz
    exact ⟨hv m, g_simple _ hz⟩
  exact Ideal.mem_span_singleton'.mpr ⟨⟨k, hk⟩, R_37.ext fun z ↦ by
    rw [hhk z, mul_comm]; rfl⟩

theorem FE_inter (S T : Set ℕ) : FE (S ∩ T) - FE S * FE T ∈ Ideal.span {gE} := by
  classical
  refine mem_span_gE_of_vanish _ fun m ↦ ?_
  change F (S ∩ T) m - F S m * F T m = 0
  have hiff : (∃ n ∈ S ∩ T, (n : ℤ) = m) ↔ (∃ n ∈ S, (n : ℤ) = m) ∧ ∃ n ∈ T, (n : ℤ) = m := by
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨⟨n, hn.1, h⟩, ⟨n, hn.2, h⟩⟩
    · rintro ⟨⟨n, hn, rfl⟩, ⟨n', hn', h⟩⟩
      have : n' = n := by exact_mod_cast h
      subst this
      exact ⟨n', ⟨hn, hn'⟩, rfl⟩
  rw [F_int, F_int, F_int]
  simp only [hiff]
  by_cases hS : ∃ n ∈ S, (n : ℤ) = m <;> by_cases hT : ∃ n ∈ T, (n : ℤ) = m <;>
    simp only [hS, hT, and_self, and_true, and_false, ite_true, ite_false] <;>
    norm_num

theorem FE_empty : FE ∅ = 0 := R_37.ext fun z ↦ by simp [FE, F]

theorem FE_singleton_notMem (i : ℕ) : FE {i} ∉ Ideal.span {gE} := by
  classical
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h1 := congrArg (fun f : R_37 ↦ (f : ℂ → ℂ) (i : ℂ)) hc
  change (c : ℂ → ℂ) i * g i = F {i} ((i : ℤ) : ℂ) at h1
  rw [F_int, ite_eq_left_of_eq_true _ _ (eq_true ⟨i, rfl, rfl⟩), g_eq_zero_iff.mpr ⟨i, by simp⟩, mul_zero] at h1
  exact zero_ne_one h1

end R_37

open R_37 in
/-- **`gl.dim R_37 ≥ 3`** for the ring of entire functions (ZFC). -/
theorem three_le_globalDimension_R_37 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} R_37 :=
  three_le_globalDimension_of_quotient
    (mem_nonZeroDivisors_of_ne_zero fun h ↦ by
      have := congrArg (fun f : R_37 ↦ (f : ℂ → ℂ) (1 / 2)) h
      have h1 : g (1 / 2) = 1 := by
        rw [g, show (1 / 2 : ℂ) * π = (π / 2 : ℝ) by push_cast; ring, ← ofReal_sin,
          Real.sin_pi_div_two, ofReal_one]
      change g (1 / 2) = 0 at this
      rw [h1] at this
      exact one_ne_zero this)
    (fun T ↦ Ideal.Quotient.mk _ (FE T))
    (fun S T ↦ by
      rw [← map_mul, Ideal.Quotient.eq]
      exact FE_inter S T)
    (by simp [FE_empty])
    (fun i h ↦ FE_singleton_notMem i (Ideal.Quotient.eq_zero_iff_mem.mp h))

end DartLean
