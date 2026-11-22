module

public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Rings.R_136.Noetherian
public import DartLean.Slop.Rings.R_136.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

@[expose] public section

open Filter Topology Function

namespace DartLean

/-! # `RING_000136 × PROP_000174` (almost maximal ring): **lacks**

Let `n ≥ 2`, `i₀ = 0`, `j = 1` and `I = (x_j) ≠ 0`.  The quotient `Q = O_n ⧸ I` is a Noetherian
local ring; were it linearly compact it would be `𝔪`-adically complete
(`isAdicComplete_of_isLinearlyCompact`).  But the images of the partial sums `∑_{k<m} k! x_{i₀}^k`
are Cauchy in `Q`, and a limit would — exactly as for non-completeness of `O_n` — restrict to the
`x_{i₀}`-axis as a holomorphic function with Taylor coefficients `k!`: restricting to that axis kills
`x_j`, so `I ⊆ lineIdeal i₀ k` for every `k`.  (Informally: `Q ≅ ℂ{z}` is a non-complete DVR.) -/

namespace R_136

/-- The iterated difference quotients `d_k = (swap dslope 0)^[k] ℓ` telescope:
`ℓ t = ∑_{j<k} d_j(0) t^j + t^k d_k(t)`. -/
theorem eq_sum_iterate_dslope (ℓ : ℂ → ℂ) (k : ℕ) (t : ℂ) :
    ℓ t = ∑ j ∈ Finset.range k, (swap dslope 0)^[j] ℓ 0 * t ^ j +
      t ^ k * (swap dslope 0)^[k] ℓ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, iterate_succ_apply']
    have := sub_smul_dslope ((swap dslope 0)^[k] ℓ) 0 t
    simp only [sub_zero, smul_eq_mul] at this
    change _ = _ + _ + t ^ (k + 1) * dslope ((swap dslope 0)^[k] ℓ) 0 t
    linear_combination (-(t ^ k)) * this

/-- No function analytic at `0 ∈ ℂ` has Taylor coefficients `k!`: if `ℓ - ∑_{j<k} j! t^j` is
divisible by `t^k` among germs analytic at `0` for every `k`, contradiction (the series
`∑ k! t^k` has radius of convergence `0`). -/
theorem not_analyticAt_factorial_taylor {ℓ : ℂ → ℂ} (hℓ : AnalyticAt ℂ ℓ 0)
    (h : ∀ k : ℕ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun t ↦ ℓ t - ∑ j ∈ Finset.range k, (j.factorial : ℂ) * t ^ j) =ᶠ[𝓝 0]
        fun t ↦ t ^ k * g t) : False := by
  obtain ⟨p, hp⟩ := hℓ
  set d : ℕ → ℂ → ℂ := fun k ↦ (swap dslope 0)^[k] ℓ with hd
  have hdp : ∀ k, HasFPowerSeriesAt (d k) (FormalMultilinearSeries.fslope^[k] p) 0 :=
    fun k ↦ hp.has_fpower_series_iterate_dslope_fslope k
  -- `d k 0 = k!`, by strong induction.
  have hd0 : ∀ k, d k 0 = k.factorial := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨g, hg, hgk⟩ := h (k + 1)
      have hsum : ∀ t, ℓ t - ∑ j ∈ Finset.range k, (j.factorial : ℂ) * t ^ j = t ^ k * d k t := by
        intro t
        rw [eq_sum_iterate_dslope ℓ k t]
        have : ∑ j ∈ Finset.range k, (swap dslope 0)^[j] ℓ 0 * t ^ j =
            ∑ j ∈ Finset.range k, (j.factorial : ℂ) * t ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [← ih j (Finset.mem_range.mp hj)]
        rw [this]; ring
      -- On a punctured neighbourhood, `d k t = k! + t * g t`.
      have hev : d k =ᶠ[𝓝[≠] 0] fun t ↦ (k.factorial : ℂ) + t * g t := by
        filter_upwards [nhdsWithin_le_nhds hgk, self_mem_nhdsWithin] with t ht htne
        have htne' : t ^ k ≠ 0 := pow_ne_zero _ htne
        simp only [Finset.sum_range_succ] at ht
        rw [← sub_sub, hsum t] at ht
        apply mul_left_cancel₀ htne'
        linear_combination ht
      have h1 : Tendsto (d k) (𝓝[≠] 0) (𝓝 (d k 0)) :=
        (hdp k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℂ ↦ (k.factorial : ℂ) + t * g t) (𝓝[≠] 0)
          (𝓝 (k.factorial : ℂ)) := by
        have : Tendsto (fun t : ℂ ↦ (k.factorial : ℂ) + t * g t) (𝓝 0)
            (𝓝 ((k.factorial : ℂ) + 0 * g 0)) :=
          tendsto_const_nhds.add (tendsto_id.mul hg.continuousAt.tendsto)
        simpa using this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (h1.congr' hev) h2
  -- Hence `p.coeff k = k!`.
  have hcoeff : ∀ k, p.coeff k = k.factorial := by
    intro k
    have : (FormalMultilinearSeries.fslope^[k] p).coeff 0 = d k 0 := (hdp k).coeff_zero _
    rwa [FormalMultilinearSeries.coeff_iterate_fslope, zero_add, hd0 k] at this
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop ((r : ℝ)⁻¹)
  have hev := (hlim.eventually (gt_mem_nhds (inv_pos.mpr hC)))
  obtain ⟨k, hk⟩ := hev.exists
  have hb := hCb k
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hcoeff k, Complex.norm_natCast] at hb
  rw [inv_pow, ← one_div, div_div] at hk
  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < r ^ k * k.factorial)
    (by linarith : (r : ℝ) ^ k * k.factorial ≤ C)
  rw [one_div C] at this
  linarith

variable {n : ℕ}

/-- The complex line through the origin in the direction of the `i₀`-th basis vector. -/
theorem analyticAt_line (i₀ : Fin n) :
    AnalyticAt ℂ (fun t : ℂ ↦ t • (Pi.single i₀ 1 : Fin n → ℂ)) 0 :=
  analyticAt_id.smul analyticAt_const

theorem tendsto_line (i₀ : Fin n) :
    Tendsto (fun t : ℂ ↦ t • (Pi.single i₀ 1 : Fin n → ℂ)) (𝓝 0) (𝓝 0) := by
  simpa using (analyticAt_line i₀).continuousAt.tendsto

/-- `F` restricted to the `i₀`-th coordinate line is divisible by `t^k` among germs of analytic
functions of one variable at `0`. -/
def LineDiv (i₀ : Fin n) (k : ℕ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    (fun t : ℂ ↦ F (t • (Pi.single i₀ 1 : Fin n → ℂ))) =ᶠ[𝓝 0] fun t ↦ t ^ k * g t

theorem LineDiv.congr {i₀ : Fin n} {k : ℕ} {F F' : (Fin n → ℂ) → ℂ} (h : LineDiv i₀ k F)
    (hFF' : F' =ᶠ[𝓝 0] F) : LineDiv i₀ k F' := by
  obtain ⟨g, hg, hFg⟩ := h
  exact ⟨g, hg, (hFF'.comp_tendsto (tendsto_line i₀)).trans hFg⟩

/-- The germs whose restriction to the `i₀`-th coordinate line vanishes to order `≥ k`. -/
def lineIdeal (i₀ : Fin n) (k : ℕ) : Ideal (holomorphicGerms n) where
  carrier := {x | ∀ (F : (Fin n → ℂ) → ℂ) (hF : AnalyticAt ℂ F 0), x = mk F hF → LineDiv i₀ k F}
  zero_mem' := by
    intro F hF hx
    rw [zero_eq_mk, mk_eq_mk_iff] at hx
    exact LineDiv.congr ⟨0, analyticAt_const, by simp⟩ hx.symm
  add_mem' := by
    intro x y hx hy H hH hxy
    obtain ⟨F, hF, rfl⟩ := exists_rep x
    obtain ⟨G, hG, rfl⟩ := exists_rep y
    obtain ⟨g₁, hg₁, h₁⟩ := hx F hF rfl
    obtain ⟨g₂, hg₂, h₂⟩ := hy G hG rfl
    rw [mk_add, mk_eq_mk_iff] at hxy
    refine LineDiv.congr ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩ hxy.symm
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    simp [ht₁, ht₂, mul_add]
  smul_mem' := by
    intro c x hx H hH hcx
    obtain ⟨C, hC, rfl⟩ := exists_rep c
    obtain ⟨F, hF, rfl⟩ := exists_rep x
    obtain ⟨g, hg, h₁⟩ := hx F hF rfl
    rw [smul_eq_mul, mk_mul, mk_eq_mk_iff] at hcx
    refine LineDiv.congr ⟨fun t ↦ C (t • (Pi.single i₀ 1 : Fin n → ℂ)) * g t,
      (hC.comp_of_eq (analyticAt_line i₀) (by simp)).mul hg, ?_⟩ hcx.symm
    filter_upwards [h₁] with t ht
    simp only [Pi.mul_apply, ht]
    ring

theorem mem_lineIdeal_mk {i₀ : Fin n} {k : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (h : mk F hF ∈ lineIdeal i₀ k) : LineDiv i₀ k F :=
  h F hF rfl

theorem lineIdeal_zero (i₀ : Fin n) : lineIdeal i₀ 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ F hF _ ↦
    ⟨fun t ↦ F (t • (Pi.single i₀ 1 : Fin n → ℂ)),
      hF.comp_of_eq (analyticAt_line i₀) (by simp), by simp⟩

theorem maximalIdeal_le_lineIdeal_one (i₀ : Fin n) :
    IsLocalRing.maximalIdeal (holomorphicGerms n) ≤ lineIdeal i₀ 1 := by
  intro x hx F hF rfl
  rw [mem_maximalIdeal_iff, eval_mk] at hx
  set ℓ : ℂ → ℂ := fun t ↦ F (t • (Pi.single i₀ 1 : Fin n → ℂ))
  have hℓ : AnalyticAt ℂ ℓ 0 := hF.comp_of_eq (analyticAt_line i₀) (by simp)
  obtain ⟨p, hp⟩ := hℓ
  refine ⟨dslope ℓ 0, ⟨_, hp.dslope_fslope⟩, Eventually.of_forall fun t ↦ ?_⟩
  have := sub_smul_dslope ℓ 0 t
  simp only [sub_zero, smul_eq_mul, ℓ, zero_smul, hx] at this
  simpa [ℓ] using this.symm

theorem lineIdeal_mul_le (i₀ : Fin n) (a b : ℕ) :
    lineIdeal i₀ a * lineIdeal i₀ b ≤ lineIdeal i₀ (a + b) := by
  refine Ideal.mul_le.mpr fun x hx y hy H hH hxy ↦ ?_
  obtain ⟨F, hF, rfl⟩ := exists_rep x
  obtain ⟨G, hG, rfl⟩ := exists_rep y
  obtain ⟨g₁, hg₁, h₁⟩ := hx F hF rfl
  obtain ⟨g₂, hg₂, h₂⟩ := hy G hG rfl
  rw [mk_mul, mk_eq_mk_iff] at hxy
  refine LineDiv.congr ⟨g₁ * g₂, hg₁.mul hg₂, ?_⟩ hxy.symm
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  simp only [Pi.mul_apply, ht₁, ht₂]
  ring

theorem maximalIdeal_pow_le_lineIdeal (i₀ : Fin n) (k : ℕ) :
    IsLocalRing.maximalIdeal (holomorphicGerms n) ^ k ≤ lineIdeal i₀ k := by
  induction k with
  | zero => simp [lineIdeal_zero]
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (maximalIdeal_le_lineIdeal_one i₀)).trans (lineIdeal_mul_le i₀ k 1)

/-- The partial sums `∑_{j<k} j! x_{i₀}^j`. -/
noncomputable def factorialPartialSum (i₀ : Fin n) (k : ℕ) : holomorphicGerms n :=
  ∑ j ∈ Finset.range k, const n (j.factorial : ℂ) * coord i₀ ^ j

theorem factorialPartialSum_eq_mk (i₀ : Fin n) (k : ℕ) :
    ∃ hP : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ ∑ j ∈ Finset.range k, (j.factorial : ℂ) * z i₀ ^ j) 0,
      factorialPartialSum i₀ k = mk _ hP := by
  induction k with
  | zero => exact ⟨analyticAt_const, by simp [factorialPartialSum, zero_eq_mk]; rfl⟩
  | succ k ih =>
    obtain ⟨hP, hk⟩ := ih
    have hc : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ z i₀) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i₀).analyticAt 0
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_range_succ]
      exact hP.add (analyticAt_const.mul (hc.pow _))
    · simp only [factorialPartialSum, Finset.sum_range_succ] at hk ⊢
      rw [hk, const_apply, coord, mk_pow, mk_mul, mk_add, mk_eq_mk_iff]
      exact Eventually.of_forall fun z ↦ by simp

theorem factorialPartialSum_sub_mem (i₀ : Fin n) {m k : ℕ} (hmk : m ≤ k) :
    factorialPartialSum i₀ k - factorialPartialSum i₀ m ∈
      IsLocalRing.maximalIdeal (holomorphicGerms n) ^ m := by
  rw [factorialPartialSum, factorialPartialSum, ← Finset.sum_Ico_eq_sub _ hmk]
  refine Submodule.sum_mem _ fun j hj ↦ Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hj).1
    (Ideal.pow_mem_pow (coord_mem_maximalIdeal i₀) j)

/-- A coordinate `x_j`, `j ≠ i₀`, vanishes identically on the `i₀`-th coordinate line. -/
theorem coord_mem_lineIdeal {i₀ j : Fin n} (hj : j ≠ i₀) (k : ℕ) :
    coord j ∈ lineIdeal i₀ k := by
  intro F hF hx
  rw [coord, mk_eq_mk_iff] at hx
  refine LineDiv.congr ⟨0, analyticAt_const, Eventually.of_forall fun t ↦ ?_⟩ hx.symm
  simp [hj]

/-- **`O_n ⧸ (x_j)` is not `𝔪`-adically precomplete** (`j ≠ i₀`). -/
theorem not_isPrecomplete_quotient {i₀ j : Fin n} (hj : j ≠ i₀)
    [IsLocalRing (holomorphicGerms n ⧸ Ideal.span {coord j})] :
    ¬ IsPrecomplete (IsLocalRing.maximalIdeal (holomorphicGerms n ⧸ Ideal.span {coord j}))
      (holomorphicGerms n ⧸ Ideal.span {coord j}) := by
  intro hpre
  set I := Ideal.span {coord j}
  set π := Ideal.Quotient.mk I
  set 𝔪 := IsLocalRing.maximalIdeal (holomorphicGerms n)
  set 𝔪Q := IsLocalRing.maximalIdeal (holomorphicGerms n ⧸ I)
  have hcomap : 𝔪Q.comap π = 𝔪 := by
    have : (𝔪Q.comap π).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
    exact IsLocalRing.eq_maximalIdeal this
  have hmapm : 𝔪.map π = 𝔪Q := by
    rw [← hcomap, Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective]
  have hmem : ∀ k (x : holomorphicGerms n ⧸ I),
      x ∈ (𝔪Q ^ k • ⊤ : Submodule (holomorphicGerms n ⧸ I) (holomorphicGerms n ⧸ I)) ↔
        x ∈ 𝔪Q ^ k := by
    intro k x; rw [smul_eq_mul, Ideal.mul_top]
  -- membership in `𝔪Q ^ k` pulls back into `lineIdeal i₀ k`
  have hpull : ∀ k (x : holomorphicGerms n), π x ∈ 𝔪Q ^ k → x ∈ lineIdeal i₀ k := by
    intro k x hx
    rw [← hmapm, ← Ideal.map_pow] at hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx
    have hxy : x - y ∈ I := by
      rw [← Ideal.Quotient.eq]; exact hyx.symm
    have hI : I ≤ lineIdeal i₀ k := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact coord_mem_lineIdeal hj k
    have := Ideal.add_mem _ (hI hxy) (maximalIdeal_pow_le_lineIdeal i₀ k hy)
    simpa using this
  obtain ⟨L, hL⟩ := hpre.prec' (fun k ↦ π (factorialPartialSum i₀ k)) fun {m k} hmk ↦ by
    rw [SModEq.sub_mem, hmem, ← map_sub, ← neg_mem_iff, ← map_neg, neg_sub, ← hmapm,
      ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (factorialPartialSum_sub_mem i₀ hmk)
  obtain ⟨L', rfl⟩ := Ideal.Quotient.mk_surjective L
  obtain ⟨F, hF, rfl⟩ := exists_rep L'
  refine not_analyticAt_factorial_taylor
    (hF.comp_of_eq (analyticAt_line i₀) (by simp)) fun k ↦ ?_
  obtain ⟨hP, hPk⟩ := factorialPartialSum_eq_mk i₀ k
  have hk := hL k
  rw [SModEq.sub_mem, hmem, ← map_sub] at hk
  have hk' := hpull k _ hk
  rw [hPk, mk_sub] at hk'
  obtain ⟨g, hg, hfg⟩ := mem_lineIdeal_mk _ hk'
  refine ⟨-g, hg.neg, ?_⟩
  filter_upwards [hfg] with t ht
  simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply] at ht ⊢
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at ht ⊢
  linear_combination -ht

end R_136

/-- **`RING_000136` is not an almost maximal ring.** -/
@[dart_ring_property]
theorem not_P_174_R_136 (prm : R_136.Param) : ¬ P_174 (R_136 prm) := by
  rintro ⟨_, h⟩
  have h1 : 1 < prm.n := prm.one_lt_n
  set i₀ : Fin prm.n := ⟨0, by omega⟩
  set j : Fin prm.n := ⟨1, h1⟩
  have hj : j ≠ i₀ := by simp [i₀, j, Fin.ext_iff]
  set I : Ideal (holomorphicGerms prm.n) := Ideal.span {R_136.coord j}
  have hcoord : R_136.coord j ≠ 0 := by
    intro h0
    rw [R_136.coord, R_136.mk_eq_zero_iff] at h0
    -- `x_j` restricted to its own axis is `t`, not eventually `0`
    have hev := h0.comp_tendsto (R_136.tendsto_line j)
    obtain ⟨t, ht, ht0⟩ :=
      (Filter.Eventually.and (f := 𝓝[≠] (0 : ℂ)) (nhdsWithin_le_nhds hev)
        (self_mem_nhdsWithin : {t : ℂ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
    exact ht0 (by simpa using ht)
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hcoord
  have hItop : I ≠ ⊤ := by
    intro htop
    have : ¬ IsUnit (R_136.coord j) := by
      simpa using R_136.coord_mem_maximalIdeal j
    exact this (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨_, hlc⟩ := h (I : Ideal (R_136 prm)) hI
  have : IsNoetherianRing (holomorphicGerms prm.n) := R_136.isNoetherianRing prm.n
  have : Nontrivial (holomorphicGerms prm.n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  have : IsLocalRing (holomorphicGerms prm.n ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hlc' : IsLinearlyCompact (holomorphicGerms prm.n ⧸ I) (holomorphicGerms prm.n ⧸ I) := hlc
  exact R_136.not_isPrecomplete_quotient hj
    (isAdicComplete_of_isLinearlyCompact hlc').toIsPrecomplete

end DartLean
