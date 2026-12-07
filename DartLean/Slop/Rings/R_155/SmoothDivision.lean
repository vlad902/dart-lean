module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # Hadamard division near a point: `u 0 = 0 ⟹ u = x · v` with `v` smooth

`exists_contDiff_mul_eq` — if `u` is `C^∞` on a neighbourhood of `0` and `u 0 = 0`, then there is
a globally smooth `v` with `u x = x · v x` near `0`.

TauCeti's Hadamard factorization (`TauCeti/Analysis/Calculus/Hadamard.lean`) needs `ContDiff ℝ ∞`
on all of `ℝ`; multiplying `u` by a smooth cut-off `χ` (built from `Real.smoothTransition`, equal
to `1` on `[-a, a]` and to `0` off `(-b, b)` with `a < b < r`, where `u` is smooth on `B(0, r)`)
produces a globally smooth function agreeing with `u` near `0`, to which it applies. -/

namespace R_155

/-! ### A smooth cut-off -/

/-- `cutoff a b` is `1` on `[-a, a]`, `0` off `(-b, b)`, and smooth, for `0 < a < b`. -/
noncomputable def cutoff (a b : ℝ) : ℝ → ℝ :=
  fun x => Real.smoothTransition ((b ^ 2 - x ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_cutoff {a b : ℝ} : ContDiff ℝ ∞ (cutoff a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

theorem cutoff_eq_one {a b x : ℝ} (hab : a < b) (ha : 0 ≤ a) (hx : |x| ≤ a) :
    cutoff a b x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hx2 : x ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [le_div_iff₀ (by nlinarith)]
  linarith

theorem cutoff_eq_zero {a b x : ℝ} (hb : b ≤ |x|) (hab : a < b) (ha : 0 ≤ a) :
    cutoff a b x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hx2 : b ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith

/-! ### The factorization -/

/-- **Hadamard division near a point.**  If `u` is `C^∞` near `0` and `u 0 = 0`, then
`u x = x · v x` near `0` for some globally smooth `v`. -/
theorem exists_contDiff_mul_eq {u : ℝ → ℝ} (hu : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ u x)
    (h0 : u 0 = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ ∀ᶠ x in 𝓝 (0 : ℝ), u x = x * v x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hu
  set a : ℝ := r / 4 with ha'
  set b : ℝ := r / 2 with hb'
  have ha0 : 0 < a := by rw [ha']; linarith
  have hab : a < b := by rw [ha', hb']; linarith
  have hbr : b < r := by rw [hb']; linarith
  -- the globally smooth function agreeing with `u` near `0`
  set F : ℝ → ℝ := fun x => cutoff a b x * u x with hF'
  have hFsmooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge |x| r with hx | hx
    · -- inside the ball where `u` is smooth
      have hxb : x ∈ Metric.ball (0 : ℝ) r := by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact contDiff_cutoff.contDiffAt.mul (hball x hxb)
    · -- outside, `F` vanishes identically near `x`
      refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ))) ?_
      have hopen : IsOpen {y : ℝ | b < |y|} := isOpen_lt continuous_const continuous_abs
      have hmem : x ∈ {y : ℝ | b < |y|} := by
        simp only [Set.mem_ofPred_eq]
        linarith
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) (fun y hy => ?_)
      simp only [Set.mem_ofPred_eq] at hy
      simp only [hF']
      rw [cutoff_eq_zero hy.le hab ha0.le, zero_mul]
  have hF0 : F 0 = 0 := by rw [hF']; simp [h0]
  refine ⟨fun y => (hadamardFactor F 0 y) 1, ?_, ?_⟩
  · exact (ContDiff.contDiff_hadamardFactor F hFsmooth 0).clm_apply contDiff_const
  · have hFy : ∀ y : ℝ, F y = y * (hadamardFactor F 0 y) 1 := by
      intro y
      have h1 := ContDiff.sub_eq_hadamardFactor_apply F (hFsmooth.of_le (by simp)) 0 y
      rw [hF0, sub_zero, sub_zero] at h1
      rw [h1, ← smul_eq_mul, ← ContinuousLinearMap.map_smul]
      norm_num
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha0] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hc : cutoff a b x = 1 := cutoff_eq_one hab ha0.le hx.le
    have := hFy x
    rw [hF'] at this
    simpa [hc] using this

end R_155

end DartLean
