module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Hairy ball theorem on `S²` (interface)

There is no `C¹` vector field on `ℝ³` that is tangent to the unit sphere and nowhere zero on it.
This is the analytic input for `¬ P_158 R_203` (the tangent bundle of `S²` is stably free but not
free — Swan), via J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed
point theorem*, Amer. Math. Monthly 85 (1978) 521–524.

The statement is fixed here so that the analytic proof (below) and the algebraic
reduction (`Rings/R_203/Properties.lean`) can be developed independently.
-/

@[expose] public section

namespace DartLean.R_203

/-- The unit sphere `S² ⊆ ℝ³` has no nowhere-vanishing `C¹` tangent vector field. -/
def Statement : Prop :=
  ¬ ∃ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 v ∧ ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → inner ℝ x (v x) = 0 ∧ v x ≠ 0

end DartLean.R_203

/-!
## The hairy ball theorem on `S²` (Milnor's analytic proof)

J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed point theorem*,
Amer. Math. Monthly 85 (1978) 521–524.

### Plan (as implemented)

Let `v` be `C¹` on `E = ℝ³`, tangent and nowhere zero on `S²`.

1. `w y = ‖v y‖⁻¹ • v y`, `u x = ‖x‖ • w (‖x‖⁻¹ • x)` (normalise, extend homogeneously).
   `‖u x‖ = ‖x‖`, `⟪x, u x⟫ = 0`, hence `‖x + t • u x‖ = √(1+t²) ‖x‖`.
2. `u` is differentiable at every `x ≠ 0`.
3. `w` is Lipschitz on `S²` (locally Lipschitz + compact), hence `u` is globally `K`-Lipschitz.
4. For `|t| K < 1`, `f_t = id + t • u` is a bijection of `E` (`ApproximatesLinearOn`), so
   `f_t '' (ball 0 1 \ {0}) = ball 0 √(1+t²) \ {0}`.
5. `det (1 + N) > 0` for `‖N‖ < 1` (IVT along `τ ↦ det (1 + τ N)`).
6. Change of variables: `√(1+t²)^3 · vol(ball 0 1) = ∫_{ball 0 1 \ {0}} det (1 + t • Du)`.
7. `t ↦ det (1 + t A)` is a cubic (3×3), so its 4th finite difference vanishes; integrating,
   `2 √(1+4h²)^3 − 8 √(1+h²)^3 + 6 = 0`.
8. That is false for `0 < h² ≤ 1` (elementary algebra).
-/

namespace DartLean.R_203.Milnor

open Metric MeasureTheory Set

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable (v : E → E)

/-- Normalisation of `v`. -/
noncomputable def w (y : E) : E := ‖v y‖⁻¹ • v y

/-- Degree-one homogeneous extension of the normalised field. -/
noncomputable def u (x : E) : E := ‖x‖ • w v (‖x‖⁻¹ • x)

variable {v}

section Step1

variable (hv : ∀ x : E, ‖x‖ = 1 → inner ℝ x (v x) = 0 ∧ v x ≠ 0)
include hv

lemma norm_w {y : E} (hy : ‖y‖ = 1) : ‖w v y‖ = 1 := by
  unfold w
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv y hy).2)]

omit hv in
lemma norm_unit {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma norm_u (x : E) : ‖u v x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [u, hx]
  · unfold u
    rw [norm_smul, norm_norm, norm_w hv (norm_unit hx), mul_one]

lemma inner_u (x : E) : inner ℝ x (u v x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := (hv _ (norm_unit hx)).1
    rw [inner_smul_left] at h1
    have h2 : inner ℝ x (v (‖x‖⁻¹ • x)) = 0 := by
      simpa [norm_ne_zero_iff.2 hx] using h1
    unfold u w
    rw [inner_smul_right, inner_smul_right, h2, mul_zero, mul_zero]

lemma norm_add_smul_u (t : ℝ) (x : E) : ‖x + t • u v x‖ = √(1 + t ^ 2) * ‖x‖ := by
  have h : ‖x + t • u v x‖ ^ 2 = (1 + t ^ 2) * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, inner_u hv, norm_smul, norm_u hv, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (x + t • u v x)), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

end Step1

section Step23

variable (hv : ∀ x : E, ‖x‖ = 1 → inner ℝ x (v x) = 0 ∧ v x ≠ 0) (hv1 : ContDiff ℝ 1 v)

include hv1 in
lemma contDiffAt_w {y : E} (hy : v y ≠ 0) : ContDiffAt ℝ 1 (w v) y := by
  have h1 : ContDiffAt ℝ 1 (fun y => ‖v y‖) y := hv1.contDiffAt.norm ℝ hy
  exact (h1.inv (norm_ne_zero_iff.2 hy)).smul hv1.contDiffAt

include hv hv1 in
lemma contDiffAt_u {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 1 (u v) x := by
  have hn : ContDiffAt ℝ 1 (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx
  have hy : ContDiffAt ℝ 1 (fun x : E => ‖x‖⁻¹ • x) x :=
    (hn.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  have hw : ContDiffAt ℝ 1 (w v) (‖x‖⁻¹ • x) :=
    contDiffAt_w hv1 (hv _ (norm_unit hx)).2
  exact hn.smul (ContDiffAt.comp (f := fun x : E => ‖x‖⁻¹ • x) x hw hy)

include hv hv1 in
lemma exists_lipschitzOnWith_w : ∃ L, LipschitzOnWith L (w v) (sphere (0 : E) 1) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere 0 1)
  intro y hy
  have hy' : ‖y‖ = 1 := by simpa using hy
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_w hv1 (hv y hy').2).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

include hv in
lemma lipschitz_u {L : NNReal} (hL : LipschitzOnWith L (w v) (sphere (0 : E) 1)) :
    LipschitzWith (1 + 2 * L) (u v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  have hL0 : (0 : ℝ) ≤ L := L.val_nonneg
  by_cases hx : x = 0
  · subst hx
    have : u v 0 = 0 := by simp [u]
    rw [this, zero_sub, norm_neg, norm_u hv, zero_sub, norm_neg]
    nlinarith [norm_nonneg y]
  by_cases hy : y = 0
  · subst hy
    have : u v 0 = 0 := by simp [u]
    rw [this, sub_zero, norm_u hv, sub_zero]
    nlinarith [norm_nonneg x]
  set a := ‖x‖⁻¹ • x
  set b := ‖y‖⁻¹ • y
  have ha : a ∈ sphere (0 : E) 1 := by simpa using norm_unit hx
  have hb : b ∈ sphere (0 : E) 1 := by simpa using norm_unit hy
  have hwab : ‖w v a - w v b‖ ≤ L * ‖a - b‖ := by
    have := hL.dist_le_mul a ha b hb
    rwa [dist_eq_norm, dist_eq_norm] at this
  have hxa : ‖x‖ • a = x := by
    simp only [a, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have hyb : ‖y‖ • b = y := by
    simp only [b, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have hkey : ‖y‖ * ‖a - b‖ ≤ 2 * ‖x - y‖ := by
    have e1 : ‖y‖ * ‖a - b‖ = ‖(‖y‖ - ‖x‖) • a + (x - y)‖ := by
      rw [← Real.norm_of_nonneg (norm_nonneg y), ← norm_smul, Real.norm_of_nonneg (norm_nonneg y)]
      congr 1
      rw [smul_sub, hyb, sub_smul, hxa]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_unit hx, mul_one, Real.norm_eq_abs]
    have := abs_norm_sub_norm_le y x
    rw [norm_sub_rev y x] at this
    linarith
  have e2 : u v x - u v y = (‖x‖ - ‖y‖) • w v a + ‖y‖ • (w v a - w v b) := by
    simp only [u, a, b, sub_smul, smul_sub]
    abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_w hv (norm_unit hx), mul_one, Real.norm_eq_abs,
    Real.norm_of_nonneg (norm_nonneg y)]
  have h3 := abs_norm_sub_norm_le x y
  have h4 : ‖y‖ * ‖w v a - w v b‖ ≤ ‖y‖ * (L * ‖a - b‖) :=
    mul_le_mul_of_nonneg_left hwab (norm_nonneg y)
  nlinarith

end Step23

section Step4

variable {K : NNReal} {t : ℝ}

lemma approx_f (hK : LipschitzWith K (u v)) :
    ApproximatesLinearOn (fun x => x + t • u v x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (‖t‖₊ * K) := by
  intro x _ y _
  have h := hK.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  have e : x + t • u v x - (y + t • u v y) - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y)
      = t • (u v x - u v y) := by
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, smul_sub]
    abel
  rw [e, norm_smul]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg t)

lemma bijective_f (hK : LipschitzWith K (u v)) (ht : |t| * K < 1) :
    Function.Bijective (fun x => x + t • u v x) := by
  have hc : Subsingleton E ∨
      ‖t‖₊ * K < ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [Real.norm_eq_abs]
  exact ⟨injOn_univ.1 ((approx_f hK).injOn hc), (approx_f hK).surjective hc⟩

variable (hv : ∀ x : E, ‖x‖ = 1 → inner ℝ x (v x) = 0 ∧ v x ≠ 0)
include hv

lemma image_f (hK : LipschitzWith K (u v)) (ht : |t| * K < 1) :
    (fun x => x + t • u v x) '' (ball (0 : E) 1 \ {0}) = ball (0 : E) √(1 + t ^ 2) \ {0} := by
  have hσ : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  ext y
  simp only [mem_image, mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hx1, hx0⟩, rfl⟩
    rw [norm_add_smul_u hv]
    refine ⟨by nlinarith [norm_nonneg x], ?_⟩
    intro h0
    have := congrArg norm h0
    rw [norm_add_smul_u hv, norm_zero] at this
    exact hx0 (norm_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hσ.ne'))
  · rintro ⟨hy1, hy0⟩
    obtain ⟨x, rfl⟩ := (bijective_f hK ht).2 y
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · rw [norm_add_smul_u hv] at hy1
      nlinarith [norm_nonneg x]
    · rintro rfl
      apply hy0
      simp [u]

end Step4

section Step5

lemma det_one_add_ne_zero (N : E →L[ℝ] E) (h : ‖N‖ < 1) : (1 + N).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (bot_lt_iff_ne_bot.1 (LinearMap.bot_lt_ker_of_det_eq_zero h0))
  have hx' : x + N x = 0 := by simpa using hx
  have : ‖x‖ ≤ ‖N‖ * ‖x‖ := by
    calc ‖x‖ = ‖N x‖ := by rw [← norm_neg (N x), ← eq_neg_of_add_eq_zero_left hx']
      _ ≤ ‖N‖ * ‖x‖ := N.le_opNorm x
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  nlinarith

lemma det_one_add_pos (N : E →L[ℝ] E) (h : ‖N‖ < 1) : 0 < (1 + N).det := by
  by_contra hneg
  push Not at hneg
  let D : ℝ → ℝ := fun τ => (1 + τ • N).det
  have hD : Continuous D :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hD0 : D 0 = 1 := by simp [D, ContinuousLinearMap.det]
  have hD1 : D 1 = (1 + N).det := by simp [D]
  have hmem : (0 : ℝ) ∈ Icc (D 1) (D 0) := ⟨by rw [hD1]; exact hneg, by rw [hD0]; norm_num⟩
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hD.continuousOn hmem
  refine det_one_add_ne_zero (τ • N) ?_ hτ0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  calc τ * ‖N‖ ≤ 1 * ‖N‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg N)
    _ < 1 := by rwa [one_mul]

end Step5

section Step7

lemma det_one_add_smul_eq (N : E →L[ℝ] E) (c : ℝ) :
    (1 + c • N).det = Matrix.det (1 + c • LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (N : E →ₗ[ℝ] E)) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [LinearMap.toMatrix_one]

lemma fd_det (N : E →L[ℝ] E) (h : ℝ) :
    (1 + (-(2 * h)) • N).det - 4 * (1 + (-h) • N).det + 6 * (1 + (0 : ℝ) • N).det
      - 4 * (1 + h • N).det + (1 + (2 * h) • N).det = 0 := by
  simp only [det_one_add_smul_eq, Matrix.det_fin_three]
  simp
  ring

end Step7

section Step8

lemma fd_sqrt_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    2 * √(1 + 4 * s) ^ 3 - 8 * √(1 + s) ^ 3 + 6 ≠ 0 := by
  intro h
  set a := √(1 + 4 * s)
  set b := √(1 + s)
  have ha2 : a ^ 2 = 1 + 4 * s := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have e1 : a ^ 3 = 4 * b ^ 3 - 3 := by linarith
  have h1 : b ^ 3 = 1 + 3 / 2 * s - 2 * s ^ 3 := by
    have h6a : (a ^ 3) ^ 2 = (1 + 4 * s) ^ 3 := by rw [← ha2]; ring
    have h6b : (b ^ 3) ^ 2 = (1 + s) ^ 3 := by rw [← hb2]; ring
    rw [e1] at h6a
    nlinarith
  have h6b : (b ^ 3) ^ 2 = (1 + s) ^ 3 := by rw [← hb2]; ring
  rw [h1] at h6b
  nlinarith [pow_pos hs0 2, pow_pos hs0 3, pow_pos hs0 4, pow_le_pow_of_le_one hs0.le hs1
    (show 4 ≤ 6 by norm_num)]

end Step8

section Step6

variable {K : NNReal} {t : ℝ}

lemma norm_smul_fderiv_lt (hK : LipschitzWith K (u v)) (ht : |t| * K < 1) (x : E) :
    ‖t • fderiv ℝ (u v) x‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |t| * ‖fderiv ℝ (u v) x‖ ≤ |t| * K :=
        mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK) (abs_nonneg t)
    _ < 1 := ht

lemma integrableOn_det (hK : LipschitzWith K (u v)) (ht : |t| * K < 1) (S : Set E)
    (hS : volume S ≠ ⊤) :
    IntegrableOn (fun x => (1 + t • fderiv ℝ (u v) x).det) S := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 2).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine Measure.integrableOn_of_bounded (M := C) hS ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_const.add ((measurable_fderiv ℝ (u v)).const_smul t))).aestronglyMeasurable
  · apply hC
    rw [mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    have := norm_smul_fderiv_lt hK ht x
    have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith

variable (hv : ∀ x : E, ‖x‖ = 1 → inner ℝ x (v x) = 0 ∧ v x ≠ 0) (hv1 : ContDiff ℝ 1 v)
include hv hv1

lemma volume_eq_integral (hK : LipschitzWith K (u v)) (ht : |t| * K < 1) :
    √(1 + t ^ 2) ^ 3 * (volume (ball (0 : E) 1)).toReal =
      ∫ x in ball (0 : E) 1 \ {0}, (1 + t • fderiv ℝ (u v) x).det := by
  set S := ball (0 : E) 1 \ {0} with hSdef
  have hSm : MeasurableSet S := measurableSet_ball.diff (measurableSet_singleton 0)
  have hSf : volume S ≠ ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt (fun x => x + t • u v x)
      (1 + t • fderiv ℝ (u v) x) S x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hd := ((contDiffAt_u hv hv1 hx0).differentiableAt one_ne_zero).hasFDerivAt
    exact ((hasFDerivAt_id x).add (hd.const_smul t)).hasFDerivWithinAt
  have hinj : InjOn (fun x => x + t • u v x) S := (bijective_f hK ht).1.injOn
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image volume hSm hderiv hinj
  rw [image_f hv hK ht] at hcov
  have hσ : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [measure_sdiff_null (measure_singleton _), Measure.addHaar_ball_of_pos _ _ hσ,
    finrank_euclideanSpace_fin] at hcov
  have hpos : ∀ x, 0 < (1 + t • fderiv ℝ (u v) x).det := fun x =>
    det_one_add_pos _ (norm_smul_fderiv_lt hK ht x)
  have hint := integrableOn_det hK ht S hSf
  have hlin : ∫⁻ x in S, ENNReal.ofReal |(1 + t • fderiv ℝ (u v) x).det| =
      ENNReal.ofReal (∫ x in S, (1 + t • fderiv ℝ (u v) x).det) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => (hpos x).le)]
    refine lintegral_congr fun x => ?_
    rw [abs_of_pos (hpos x)]
  rw [hlin] at hcov
  have h0 : 0 ≤ ∫ x in S, (1 + t • fderiv ℝ (u v) x).det :=
    setIntegral_nonneg hSm fun x _ => (hpos x).le
  have := congrArg ENNReal.toReal hcov
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  exact this.symm

end Step6

end DartLean.R_203.Milnor

namespace DartLean.R_203

open Metric MeasureTheory Set Milnor

/-- **Hairy ball theorem** for `S²` (Milnor's analytic proof). -/
theorem statement : Statement := by
  rintro ⟨v, hv1, hv⟩
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_w hv hv1
  have hK := lipschitz_u hv hL
  set K : NNReal := 1 + 2 * L
  have hK1 : (1 : ℝ) ≤ K := by
    have : (0 : ℝ) ≤ L := L.val_nonneg
    simp only [K]; push_cast; linarith
  set h : ℝ := 1 / (4 * K)
  have hh0 : 0 < h := by positivity
  have hhK : h * K = 1 / 4 := by simp only [h]; field_simp
  have hh1 : h ≤ 1 / 4 := by nlinarith
  have hsmall : ∀ t : ℝ, |t| ≤ 2 * h → |t| * K < 1 := fun t ht => by
    nlinarith [NNReal.coe_nonneg K]
  let S := ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => (1 + t • fderiv ℝ (u v) x).det
  have hSf : volume S ≠ ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have hI : ∀ t : ℝ, |t| ≤ 2 * h →
      √(1 + t ^ 2) ^ 3 * (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal =
        ∫ x in S, g t x := fun t ht => volume_eq_integral hv hv1 hK (hsmall t ht)
  have hi : ∀ t : ℝ, |t| ≤ 2 * h → IntegrableOn (g t) S := fun t ht =>
    integrableOn_det hK (hsmall t ht) S hSf
  have ha1 : |-(2 * h)| ≤ 2 * h := by rw [abs_neg, abs_of_pos (by positivity)]
  have ha2 : |-h| ≤ 2 * h := by rw [abs_neg, abs_of_pos hh0]; linarith
  have ha3 : |(0 : ℝ)| ≤ 2 * h := by rw [abs_zero]; positivity
  have ha4 : |h| ≤ 2 * h := by rw [abs_of_pos hh0]; linarith
  have ha5 : |2 * h| ≤ 2 * h := by rw [abs_of_pos (by positivity)]
  have hfd : ∫ x in S, (g (-(2 * h)) x - 4 * g (-h) x + 6 * g 0 x - 4 * g h x + g (2 * h) x) =
      0 := by
    simp only [g, fd_det, integral_zero]
  rw [integral_add, integral_sub, integral_add, integral_sub, integral_const_mul,
    integral_const_mul, integral_const_mul, ← hI _ ha1, ← hI _ ha2, ← hI _ ha3, ← hI _ ha4,
    ← hI _ ha5] at hfd
  rotate_left
  all_goals try first
    | exact hi _ ha1 | exact hi _ ha5 | exact (hi _ ha2).const_mul 4
    | exact (hi _ ha3).const_mul 6 | exact (hi _ ha4).const_mul 4
    | exact (hi _ ha1).sub ((hi _ ha2).const_mul 4)
    | exact ((hi _ ha1).sub ((hi _ ha2).const_mul 4)).add ((hi _ ha3).const_mul 6)
    | exact (((hi _ ha1).sub ((hi _ ha2).const_mul 4)).add ((hi _ ha3).const_mul 6)).sub
        ((hi _ ha4).const_mul 4)
  have hV : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have key : (2 * √(1 + 4 * h ^ 2) ^ 3 - 8 * √(1 + h ^ 2) ^ 3 + 6) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = 0 := by
    have e1 : (-(2 * h)) ^ 2 = 4 * h ^ 2 := by ring
    have e2 : (-h) ^ 2 = h ^ 2 := by ring
    have e5 : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
    rw [e1, e2, e5] at hfd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, one_pow, one_mul] at hfd
    linear_combination hfd
  rcases mul_eq_zero.1 key with h1 | h1
  · exact fd_sqrt_ne_zero (s := h ^ 2) (by positivity) (by nlinarith) h1
  · exact hV.ne' h1

end DartLean.R_203
