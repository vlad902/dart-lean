module

public import DartLean.Slop.Rings.R_155.ExpNegInvGlueComp
public import DartLean.Slop.Rings.R_155.Properties
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal

@[expose] public section

/-!
# `R_155 = C^∞_0(ℝ)`: `gl.dim ≥ 3` (ZFC)

The smooth analogue of `Slop/Rings/R_130/GlobalDim.lean`.  Write `w = expNegInvGlue` (the flat
weight `e^{-1/t}` on `t > 0`, `0` on `t ≤ 0`) and localize at
`M = {u | u(t) ≠ 0 for all small t > 0}`; `gl.dim M⁻¹R ≤ gl.dim R`
(`globalDimension_localization_le`).

* `f(t) = w(t)(1 - cos(2π/t))` vanishes, for `t > 0`, only at the `1/n`; so it is a
  non-zero-divisor of `M⁻¹R` (`fL_mem`).
* For `T ⊆ ℕ` let `φ_T(σ) = χ_T(round σ) β(σ - round σ)`, where `β` is a smooth bump equal to
  `1` on `[-3/10, 3/10]` and to `0` off `(-2/5, 2/5)`, and `χ_T(n) = 1` iff
  `n = m ≥ 0` with `(Nat.unpair m).1 ∈ T`.  `φ_T` has bounded derivatives, so
  `N_T(t) = φ_T(1/t) w(t)` is smooth (`R_155.contDiff_comp_inv_mul`), and
  `e_T = [N_T / w] ∈ M⁻¹R ⧸ (f)` is a Boolean family of idempotents:
  `φ_S φ_T - φ_{S∩T} = (1 - cos 2πσ) · ρ` with `ρ = χ_{S∩T}(round σ) γ(σ - round σ)`,
  `γ = (β² - β)/(1 - cos 2πu)` smooth because `β² - β` vanishes near `u = 0` (`key`).
* `e_{i} ≠ 0`: at `t = 1/m`, `m = ⟪i, k⟫`, `f` vanishes but `N_{i}` does not.

Then `three_le_globalDimension_of_quotient` (Osofsky's Theorem A at `ℵ₁` plus Kaplansky's first
change of rings) gives `gl.dim R_155 ≥ 3`.  With `2^ℵ₀ = ℵₙ` the same construction gives
`≥ n + 2`.
-/

open Filter Topology Polynomial
open scoped Real ContDiff

namespace DartLean

namespace R_155.GlDim

/-! ### Plateau functions with bounded derivatives -/

/-- `Φ c γ σ = c(round σ) · γ(σ - round σ)`. -/
noncomputable def Φ (c : ℤ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) : ℝ := c (round σ) * γ (σ - round σ)

/-- `γ` vanishes for `|u| > 9/20`. -/
def Small (γ : ℝ → ℝ) : Prop := ∀ u : ℝ, 9 / 20 < |u| → γ u = 0

theorem Small.deriv {γ : ℝ → ℝ} (h : Small γ) : Small (deriv γ) := fun u hu ↦ by
  have ho : IsOpen {u : ℝ | 9 / 20 < |u|} := isOpen_lt continuous_const continuous_abs
  have : γ =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [ho.mem_nhds hu] with y hy using h y hy
  rw [this.deriv_eq, deriv_const]

theorem Small.iteratedDeriv {γ : ℝ → ℝ} (h : Small γ) (i : ℕ) : Small (iteratedDeriv i γ) := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem hasDerivAt_Φ (c : ℤ → ℝ) {γ : ℝ → ℝ} (hγ : Differentiable ℝ γ) (hs : Small γ)
    (σ : ℝ) : HasDerivAt (Φ c γ) (Φ c (deriv γ) σ) σ := by
  by_cases hσ : |σ - round σ| < 47 / 100
  · set n := round σ with hn
    have hball : ∀ᶠ y in 𝓝 σ, |y - σ| < 3 / 100 := by
      filter_upwards [Metric.ball_mem_nhds σ (by norm_num : (0 : ℝ) < 3 / 100)] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hev : (fun y ↦ c n * γ (y - n)) =ᶠ[𝓝 σ] Φ c γ := by
      filter_upwards [hball] with y hy
      have hr : round y = n := by
        rw [round_eq_iff]
        rw [abs_lt] at hσ hy
        constructor <;> linarith
      simp [Φ, hr]
    have hd : HasDerivAt (fun y ↦ c n * γ (y - n)) (c n * deriv γ (σ - n)) σ :=
      ((hγ (σ - n)).hasDerivAt.comp_sub_const σ (n : ℝ)).const_mul (c n)
    exact hd.congr_of_eventuallyEq hev.symm
  · push Not at hσ
    have hball : ∀ᶠ y in 𝓝 σ, |y - σ| < 1 / 100 := by
      filter_upwards [Metric.ball_mem_nhds σ (by norm_num : (0 : ℝ) < 1 / 100)] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hev : Φ c γ =ᶠ[𝓝 σ] fun _ ↦ 0 := by
      filter_upwards [hball] with y hy
      have h1 := round_le σ (round y)
      have h2 : |σ - round y| ≤ |σ - y| + |y - round y| := abs_sub_le _ _ _
      have h3 : |σ - y| = |y - σ| := abs_sub_comm _ _
      simp only [Φ, hs _ (show 9 / 20 < |y - round y| by linarith), mul_zero]
    have h0 : Φ c (deriv γ) σ = 0 := by
      simp only [Φ, hs.deriv _ (show 9 / 20 < |σ - round σ| by linarith), mul_zero]
    rw [h0]
    exact (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hev

theorem deriv_Φ (c : ℤ → ℝ) {γ : ℝ → ℝ} (hγ : Differentiable ℝ γ) (hs : Small γ) :
    deriv (Φ c γ) = Φ c (deriv γ) :=
  funext fun σ ↦ (hasDerivAt_Φ c hγ hs σ).deriv

theorem contDiff_deriv' {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (deriv γ) := by
  simpa using hγ.iterate_deriv 1

theorem contDiff_Φ (c : ℤ → ℝ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hs : Small γ) :
    ContDiff ℝ ∞ (Φ c γ) := by
  refine contDiff_infty.2 fun m ↦ ?_
  induction m generalizing γ with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_Φ c (hγ.differentiable (by simp)) hs x).continuousAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦
      (hasDerivAt_Φ c (hγ.differentiable (by simp)) hs x).differentiableAt, by simp, ?_⟩
    rw [deriv_Φ c (hγ.differentiable (by simp)) hs]
    exact ihm (contDiff_deriv' hγ) hs.deriv

theorem iteratedDeriv_Φ (c : ℤ → ℝ) (i : ℕ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hs : Small γ) :
    iteratedDeriv i (Φ c γ) = Φ c (iteratedDeriv i γ) := by
  induction i generalizing γ with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_Φ c (hγ.differentiable (by simp)) hs]
    exact ih (contDiff_deriv' hγ) hs.deriv

theorem bdd_Φ {c : ℤ → ℝ} (hc : ∀ n, |c n| ≤ 1) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hs : Small γ) : ∀ i, ∃ C, ∀ σ, |iteratedDeriv i (Φ c γ) σ| ≤ C := by
  intro i
  have hcont : Continuous (iteratedDeriv i γ) := hγ.continuous_iteratedDeriv i (by simp)
  have hcs : HasCompactSupport (iteratedDeriv i γ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (9 / 20)) fun u hu ↦ ?_
    refine (hs.iteratedDeriv i) u ?_
    simpa [Metric.mem_closedBall, Real.dist_eq] using hu
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨C, fun σ ↦ ?_⟩
  rw [iteratedDeriv_Φ c i hγ hs, Φ, abs_mul]
  have := hC (σ - round σ)
  rw [Real.norm_eq_abs] at this
  calc |c (round σ)| * |iteratedDeriv i γ (σ - round σ)| ≤ 1 * C :=
        mul_le_mul (hc _) this (abs_nonneg _) zero_le_one
    _ = C := one_mul C

/-! ### The bump `β` and the quotient `γ = (β² - β)/(1 - cos 2πu)` -/

/-- The bump: `1` on `[-3/10, 3/10]`, `0` off `(-2/5, 2/5)`. -/
noncomputable def bb : ContDiffBump (0 : ℝ) := ⟨3 / 10, 2 / 5, by norm_num, by norm_num⟩

/-- `β = bb`. -/
noncomputable def β (u : ℝ) : ℝ := bb u

theorem contDiff_β : ContDiff ℝ ∞ β := bb.contDiff

theorem β_eq_one {u : ℝ} (hu : |u| ≤ 3 / 10) : β u = 1 :=
  bb.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bb] using hu)

theorem β_eq_zero {u : ℝ} (hu : 2 / 5 ≤ |u|) : β u = 0 :=
  bb.zero_of_le_dist (by simpa [Real.dist_eq, bb] using hu)

theorem small_β : Small β := fun u hu ↦ β_eq_zero (by linarith)

/-- `γ = (β² - β)/(1 - cos 2πu)`. -/
noncomputable def γρ (u : ℝ) : ℝ := (β u ^ 2 - β u) / (1 - Real.cos (2 * π * u))

theorem small_γρ : Small γρ := fun u hu ↦ by
  simp [γρ, β_eq_zero (show 2 / 5 ≤ |u| by linarith)]

theorem cos_ne_one {u : ℝ} (h1 : 3 / 10 ≤ |u|) (h2 : |u| ≤ 2 / 5) :
    1 - Real.cos (2 * π * u) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (by linarith)
  have hu : u = n := by
    have := Real.pi_pos
    nlinarith
  rw [hu] at h1 h2
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num at h1
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    linarith

theorem contDiff_γρ : ContDiff ℝ ∞ γρ := by
  refine contDiff_iff_contDiffAt.2 fun u ↦ ?_
  have hnum : ContDiff ℝ ∞ fun u ↦ β u ^ 2 - β u := (contDiff_β.pow 2).sub contDiff_β
  have hden : ContDiff ℝ ∞ fun u : ℝ ↦ 1 - Real.cos (2 * π * u) :=
    contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  by_cases h1 : |u| < 3 / 10
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ)) ?_
    have ho : IsOpen {y : ℝ | |y| < 3 / 10} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds h1] with y hy
    simp [γρ, β_eq_one (le_of_lt hy)]
  by_cases h2 : 2 / 5 < |u|
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ)) ?_
    have ho : IsOpen {y : ℝ | 2 / 5 < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds h2] with y hy
    simp [γρ, β_eq_zero (le_of_lt hy)]
  push Not at h1 h2
  exact hnum.contDiffAt.div hden.contDiffAt (cos_ne_one h1 h2)

theorem γρ_mul (u : ℝ) (hu : |u| ≤ 1 / 2) :
    (1 - Real.cos (2 * π * u)) * γρ u = β u ^ 2 - β u := by
  by_cases h0 : 1 - Real.cos (2 * π * u) = 0
  · obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (by linarith)
    have hun : u = n := by
      have := Real.pi_pos
      nlinarith
    have hn0 : n = 0 := by
      by_contra hn0
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hun] at hu
      linarith
    rw [hun, hn0, Int.cast_zero, β_eq_one (by norm_num)]
    simp
  · rw [γρ]
    field_simp

/-! ### The coefficient sets -/

open Classical in
/-- `χ_T(n) = 1` iff `n = m ≥ 0` with `(Nat.unpair m).1 ∈ T`. -/
noncomputable def cT (T : Set ℕ) (n : ℤ) : ℝ :=
  if ∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℤ) = n then 1 else 0

theorem abs_cT_le (T : Set ℕ) (n : ℤ) : |cT T n| ≤ 1 := by
  unfold cT; split_ifs <;> simp

theorem cT_inter (S T : Set ℕ) (n : ℤ) : cT (S ∩ T) n = cT S n * cT T n := by
  have key : (∃ m : ℕ, (Nat.unpair m).1 ∈ S ∩ T ∧ (m : ℤ) = n) ↔
      (∃ m : ℕ, (Nat.unpair m).1 ∈ S ∧ (m : ℤ) = n) ∧
        (∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℤ) = n) := by
    constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨⟨m, hm.1, h⟩, ⟨m, hm.2, h⟩⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', h⟩⟩
      have : m' = m := by exact_mod_cast h
      subst this
      exact ⟨m', ⟨hm, hm'⟩, rfl⟩
  unfold cT
  by_cases hS : ∃ m : ℕ, (Nat.unpair m).1 ∈ S ∧ (m : ℤ) = n
  · by_cases hT : ∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℤ) = n
    · simp only [hS, hT, key.2 ⟨hS, hT⟩, ↓reduceIte, mul_one]
    · have hST : ¬∃ m : ℕ, (Nat.unpair m).1 ∈ S ∩ T ∧ (m : ℤ) = n := fun h ↦ hT (key.1 h).2
      simp only [hS, hT, hST, ↓reduceIte, mul_zero]
  · have hST : ¬∃ m : ℕ, (Nat.unpair m).1 ∈ S ∩ T ∧ (m : ℤ) = n := fun h ↦ hS (key.1 h).1
    simp only [hS, hST, ↓reduceIte, zero_mul]

/-- The key identity `φ_S φ_T - φ_{S∩T} = (1 - cos 2πσ) ρ_{S∩T}`. -/
theorem key (S T : Set ℕ) (σ : ℝ) :
    Φ (cT S) β σ * Φ (cT T) β σ - Φ (cT (S ∩ T)) β σ =
      (1 - Real.cos (2 * π * σ)) * Φ (cT (S ∩ T)) γρ σ := by
  have hcos : Real.cos (2 * π * σ) = Real.cos (2 * π * (σ - round σ)) := by
    rw [show 2 * π * σ = 2 * π * (σ - round σ) + ((round σ : ℤ) : ℝ) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
  have hγ := γρ_mul (σ - round σ) (abs_sub_round σ)
  simp only [Φ, cT_inter]
  rw [hcos]
  linear_combination (-(cT S (round σ) * cT T (round σ))) * hγ

/-! ### The flat weight and the elements of `R_155` -/

open R_155 R_155 R_155

/-- `σ ↦ cos (2πσ)`. -/
noncomputable def cos2 (σ : ℝ) : ℝ := Real.cos (2 * π * σ)

theorem contDiff_glue_cos2 : ContDiff ℝ ∞ fun t ↦ cos2 t⁻¹ * expNegInvGlue t :=
  contDiff_comp_inv_mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    (bdd_iteratedDeriv_cos_mul (2 * π))

theorem contDiff_glue_Φ (c : ℤ → ℝ) (hc : ∀ n, |c n| ≤ 1) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hs : Small γ) : ContDiff ℝ ∞ fun t ↦ Φ c γ t⁻¹ * expNegInvGlue t :=
  contDiff_comp_inv_mul (contDiff_Φ c hγ hs) (bdd_Φ hc hγ hs)

/-- The weight `w = expNegInvGlue`. -/
noncomputable def wR : R_155 := gmk expNegInvGlue (SmoothNear0.of_contDiff expNegInvGlue.contDiff)

/-- `N_T(t) = φ_T(1/t) w(t)`. -/
noncomputable def NF (T : Set ℕ) (t : ℝ) : ℝ := Φ (cT T) β t⁻¹ * expNegInvGlue t

theorem contDiff_NF (T : Set ℕ) : ContDiff ℝ ∞ (NF T) :=
  contDiff_glue_Φ _ (abs_cT_le T) contDiff_β small_β

noncomputable def NR (T : Set ℕ) : R_155 := gmk (NF T) (SmoothNear0.of_contDiff (contDiff_NF T))

/-- `f(t) = w(t)(1 - cos(2π/t))`. -/
noncomputable def fF (t : ℝ) : ℝ := expNegInvGlue t - cos2 t⁻¹ * expNegInvGlue t

theorem contDiff_fF : ContDiff ℝ ∞ fF := expNegInvGlue.contDiff.sub contDiff_glue_cos2

noncomputable def fR : R_155 := gmk fF (SmoothNear0.of_contDiff contDiff_fF)

/-- The quotient `c(t) = -ρ(1/t) w(t)²`. -/
noncomputable def cF (S T : Set ℕ) (t : ℝ) : ℝ :=
  -(Φ (cT (S ∩ T)) γρ t⁻¹ * expNegInvGlue t * expNegInvGlue t)

theorem contDiff_cF (S T : Set ℕ) : ContDiff ℝ ∞ (cF S T) :=
  ((contDiff_glue_Φ _ (abs_cT_le _) contDiff_γρ small_γρ).mul expNegInvGlue.contDiff).neg

noncomputable def cR (S T : Set ℕ) : R_155 := gmk (cF S T) (SmoothNear0.of_contDiff (contDiff_cF S T))

theorem hbase (S T : Set ℕ) : (wR * NR (S ∩ T) - NR S * NR T) * wR = fR * cR S T := by
  refine Subtype.ext ?_
  change ((↑expNegInvGlue : Germ (𝓝 (0 : ℝ)) ℝ) * ↑(NF (S ∩ T)) - ↑(NF S) * ↑(NF T)) *
    ↑expNegInvGlue = (↑fF : Germ (𝓝 (0 : ℝ)) ℝ) * ↑(cF S T)
  simp only [← Germ.coe_mul, ← Germ.coe_sub]
  congr 1
  funext t
  simp only [Pi.mul_apply, Pi.sub_apply, NF, fF, cF, cos2]
  linear_combination (-(expNegInvGlue t) ^ 3) * key S T t⁻¹

/-! ### The localization -/

theorem rep_eventuallyEq {x : R_155} {g : ℝ → ℝ} (h : gv x = ↑g) : rep x =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp ((coe_rep x).symm.trans h)

/-- Germs nonvanishing on some `(0, ε)`. -/
noncomputable def M : Submonoid R_155 where
  carrier := {u | ∀ᶠ t in 𝓝[>] (0 : ℝ), rep u t ≠ 0}
  mul_mem' {a b} ha hb := by
    have h := rep_eventuallyEq (x := a * b) (g := rep a * rep b)
      (by rw [gv_mul, coe_rep, coe_rep, Germ.coe_mul])
    filter_upwards [ha, hb, h.filter_mono nhdsWithin_le_nhds] with t hta htb ht
    rw [ht]
    exact mul_ne_zero hta htb
  one_mem' := by
    have h := rep_eventuallyEq (x := 1) (g := 1) gv_one
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [ht]
    exact one_ne_zero

theorem wR_mem : wR ∈ M := by
  have h := rep_eventuallyEq (x := wR) (g := expNegInvGlue) rfl
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
  rw [ht]
  exact (expNegInvGlue.pos_of_pos htpos).ne'

open FlatChangeOfRings

/-- `f` in `M⁻¹ R`. -/
noncomputable abbrev fL : Localization M := algebraMap R_155 (Localization M) fR

theorem mk_mem_span {D c : R_155} (h : D * wR = fR * c) (s : M) :
    Localization.mk D s ∈ Ideal.span {fL} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨Localization.mk c (s * ⟨wR, wR_mem⟩), ?_⟩
  change _ * algebraMap R_155 (Localization M) fR = _
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, one_mul, mul_one]
  linear_combination (-(s : R_155)) * h

/-- `e T = [N_T / w]`. -/
noncomputable def e (T : Set ℕ) : Bq fL :=
  Ideal.Quotient.mk _ (Localization.mk (NR T) ⟨wR, wR_mem⟩)

theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := by
  rw [e, e, e, ← map_mul, Ideal.Quotient.eq, Localization.mk_mul,
    show Localization.mk (NR (S ∩ T)) (⟨wR, wR_mem⟩ : M) =
      Localization.mk (wR * NR (S ∩ T)) (⟨wR, wR_mem⟩ * ⟨wR, wR_mem⟩) by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_mul]; ring⟩,
    Localization.sub_mk]
  refine mk_mem_span (c := wR * wR * cR S T) ?_ _
  simp only [Submonoid.coe_mul]
  linear_combination (wR * wR) * hbase S T

theorem NR_empty : NR ∅ = 0 := by
  refine Subtype.ext ?_
  change (↑(NF ∅) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ)
  congr 1
  funext t
  simp [NF, Φ, cT]

theorem e_empty : e ∅ = 0 := by
  rw [e, NR_empty, Localization.mk_zero, map_zero]

theorem fF_eq_zero_iff {t : ℝ} (ht : 0 < t) : fF t = 0 ↔ ∃ n : ℤ, t⁻¹ = n := by
  have hw := (expNegInvGlue.pos_of_pos ht).ne'
  rw [fF, cos2, show ∀ a b : ℝ, a - b * a = a * (1 - b) from fun _ _ ↦ by ring, mul_eq_zero,
    or_iff_right hw, sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := Real.pi_pos
    nlinarith
  · rw [h]; ring

theorem fL_mem : fL ∈ nonZeroDivisors (Localization M) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ↦ ?_
  refine Localization.induction_on a fun ⟨c, u⟩ ha ↦ ?_
  change Localization.mk c u * algebraMap R_155 (Localization M) fR = 0 at ha
  change Localization.mk c u = 0
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff] at ha
  obtain ⟨v, hv⟩ := ha
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨wR, wR_mem⟩, ?_⟩
  -- the pointwise relation `v c f = 0`
  have hrel := rep_eventuallyEq (x := (v : R_155) * (c * fR)) (g := 0)
    (by rw [hv]; rfl)
  have hprod := rep_eventuallyEq (x := (v : R_155) * (c * fR)) (g := rep v * (rep c * fF))
    (by rw [gv_mul, gv_mul, coe_rep (v : R_155), coe_rep c]; rfl)
  have hz : ∀ᶠ t in 𝓝 (0 : ℝ), t ∉ Set.range (fun n : ℤ ↦ (n : ℝ)⁻¹) →
      expNegInvGlue t * rep c t = 0 := by
    have hv' := eventually_nhdsWithin_iff.mp v.property
    filter_upwards [hrel, hprod, hv'] with t h1 h2 h3 htZ
    rcases le_or_gt t 0 with ht | ht
    · rw [expNegInvGlue.zero_of_nonpos ht, zero_mul]
    · have h4 : rep v t * (rep c t * fF t) = 0 := by simpa using h2.symm.trans h1
      have hf : fF t ≠ 0 := fun hf ↦ by
        obtain ⟨n, hn⟩ := (fF_eq_zero_iff ht).mp hf
        exact htZ ⟨n, show ((n : ℝ))⁻¹ = t by rw [← hn, inv_inv]⟩
      have := (mul_eq_zero.mp h4).resolve_left (h3 ht)
      rw [(mul_eq_zero.mp this).resolve_right hf, mul_zero]
  have h0 := eventually_zero_of_countable
    (expNegInvGlue.contDiff.contDiffAt.mul (rep_contDiffAt c)) (Set.countable_range _) hz
  refine DartLean.R_155.gv_injective ?_
  rw [gv_mul, gv_zero, coe_rep c]
  change (↑expNegInvGlue : Germ (𝓝 (0 : ℝ)) ℝ) * ↑(rep c) = ↑(0 : ℝ → ℝ)
  rw [← Germ.coe_mul]
  exact Germ.coe_eq.mpr h0

theorem e_singleton_ne_zero (i : ℕ) : e {i} ≠ 0 := by
  intro h
  rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  revert ha
  refine Localization.induction_on a fun ⟨c, u⟩ ha ↦ ?_
  change Localization.mk c u * algebraMap R_155 (Localization M) fR = _ at ha
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at ha
  obtain ⟨v, hv⟩ := ha
  simp only [mul_one] at hv
  -- pass to representatives
  have h1 := rep_eventuallyEq (x := (v : R_155) * (wR * (c * fR)))
    (g := rep v * (expNegInvGlue * (rep c * fF)))
    (by rw [gv_mul, gv_mul, gv_mul, coe_rep (v : R_155), coe_rep c]; rfl)
  have h2 := rep_eventuallyEq (x := (v : R_155) * ((u : R_155) * NR {i}))
    (g := rep v * (rep u * NF {i}))
    (by rw [gv_mul, gv_mul, coe_rep (v : R_155), coe_rep (u : R_155)]; rfl)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), rep v t ≠ 0 ∧ rep u t ≠ 0 ∧
      rep v t * (expNegInvGlue t * (rep c t * fF t)) = rep v t * (rep u t * NF {i} t) := by
    filter_upwards [v.property, u.property, h1.filter_mono nhdsWithin_le_nhds,
      h2.filter_mono nhdsWithin_le_nhds] with t hvt hut h1t h2t
    refine ⟨hvt, hut, ?_⟩
    have e1 : rep ((v : R_155) * (wR * (c * fR))) t = rep ((v : R_155) * ((u : R_155) * NR {i})) t :=
      by rw [hv]
    simpa using h1t.symm.trans (e1.trans h2t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hall)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set m := Nat.pair i k with hm
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.right_le_pair i k
  have hmpos : (0 : ℝ) < m := by
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  set t₀ : ℝ := (m : ℝ)⁻¹
  have ht₀ : 0 < t₀ := inv_pos.mpr hmpos
  have hdist : dist t₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]
    rw [div_lt_iff₀ hε] at hk
    rw [inv_lt_iff_one_lt_mul₀ hmpos]
    nlinarith
  obtain ⟨hvt, hut, heq⟩ := hball hdist ht₀
  have hf0 : fF t₀ = 0 := (fF_eq_zero_iff ht₀).mpr ⟨m, by simp [t₀]⟩
  have hN : NF {i} t₀ = expNegInvGlue t₀ := by
    have hr : round (t₀⁻¹) = (m : ℤ) := by simp [t₀]
    have hc : cT {i} (m : ℤ) = 1 := by
      unfold cT
      split_ifs with h
      · rfl
      · exact absurd ⟨m, by simp [hm], rfl⟩ h
    simp only [NF, Φ, hr, hc, one_mul]
    rw [show t₀⁻¹ - ((m : ℤ) : ℝ) = 0 by simp [t₀], β_eq_one (by norm_num), one_mul]
  rw [hf0, hN, mul_zero, mul_zero, mul_zero] at heq
  exact mul_ne_zero hvt (mul_ne_zero hut (expNegInvGlue.pos_of_pos ht₀).ne') heq.symm

end R_155.GlDim

open R_155.GlDim in
/-- **`gl.dim C^∞_0(ℝ) ≥ 3`** (ZFC).  DART `DIM_000004` lower bound for `RING_000155`. -/
theorem three_le_globalDimension_R_155 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} R_155 :=
  (three_le_globalDimension_of_quotient fL_mem e e_inter e_empty e_singleton_ne_zero).trans
    (globalDimension_localization_le M)

end DartLean
