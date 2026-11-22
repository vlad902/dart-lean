module

public import DartLean.Slop.Rings.R_136.Basic
public import DartLean.Slop.Rings.R_136.Hadamard
public import DartLean.Slop.Rings.R_136.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Analysis.Complex.Cardinality
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Filter Topology

namespace DartLean

namespace R_136

variable {n : ℕ}

/-- The ideal of germs vanishing (near the origin) on the image of a linear endomorphism `π`:
`{x | x ∘ π = 0}`, the kernel of precomposition with `π`. -/
def vanishIdeal (π : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : Ideal (holomorphicGerms n) where
  carrier := {x | ∀ (F : (Fin n → ℂ) → ℂ) (hF : AnalyticAt ℂ F 0), x = mk F hF →
    (F ∘ π) =ᶠ[𝓝 0] 0}
  zero_mem' := by
    intro F hF hx
    rw [zero_eq_mk, mk_eq_mk_iff] at hx
    exact (hx.symm.comp_tendsto (by simpa using π.continuous.tendsto 0)).trans (by rfl)
  add_mem' := by
    intro x y hx hy H hH hxy
    obtain ⟨F, hF, rfl⟩ := exists_rep x
    obtain ⟨G, hG, rfl⟩ := exists_rep y
    rw [mk_add, mk_eq_mk_iff] at hxy
    have hπ : Tendsto π (𝓝 0) (𝓝 0) := by simpa using π.continuous.tendsto 0
    filter_upwards [hxy.symm.comp_tendsto hπ, hx F hF rfl, hy G hG rfl] with w hw hxw hyw
    simp only [Function.comp_apply, Pi.add_apply, Pi.zero_apply] at hw hxw hyw ⊢
    rw [hw, hxw, hyw, add_zero]
  smul_mem' := by
    intro c x hx H hH hcx
    obtain ⟨C, hC, rfl⟩ := exists_rep c
    obtain ⟨F, hF, rfl⟩ := exists_rep x
    rw [smul_eq_mul, mk_mul, mk_eq_mk_iff] at hcx
    have hπ : Tendsto π (𝓝 0) (𝓝 0) := by simpa using π.continuous.tendsto 0
    filter_upwards [hcx.symm.comp_tendsto hπ, hx F hF rfl] with w hw hxw
    simp only [Function.comp_apply, Pi.mul_apply, Pi.zero_apply] at hw hxw ⊢
    rw [hw, hxw, mul_zero]

theorem mem_vanishIdeal_mk {π : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    (hF : AnalyticAt ℂ F 0) : mk F hF ∈ vanishIdeal π ↔ (F ∘ π) =ᶠ[𝓝 0] 0 := by
  refine ⟨fun h ↦ h F hF rfl, fun h G hG hFG ↦ ?_⟩
  rw [mk_eq_mk_iff] at hFG
  have hπ : Tendsto π (𝓝 0) (𝓝 0) := by simpa using π.continuous.tendsto 0
  exact (hFG.symm.comp_tendsto hπ).trans h

instance vanishIdeal_isPrime (π : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : (vanishIdeal π).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : holomorphicGerms n) ∈ vanishIdeal π := h ▸ Submodule.mem_top
    rw [one_eq_mk, mem_vanishIdeal_mk] at h1
    simpa using h1.self_of_nhds
  mem_or_mem' := by
    intro x y hxy
    obtain ⟨F, hF, rfl⟩ := exists_rep x
    obtain ⟨G, hG, rfl⟩ := exists_rep y
    rw [mk_mul, mem_vanishIdeal_mk] at hxy
    rw [mem_vanishIdeal_mk, mem_vanishIdeal_mk]
    exact eventuallyEq_zero_or_of_mul (hF.comp_of_eq (π.analyticAt 0) (map_zero π))
      (hG.comp_of_eq (π.analyticAt 0) (map_zero π)) hxy

/-- Kill the first `i` coordinates. -/
noncomputable def killFirst (n i : ℕ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ if (j : ℕ) < i then 0 else ContinuousLinearMap.proj j

theorem killFirst_apply (i : ℕ) (w : Fin n → ℂ) (j : Fin n) :
    killFirst n i w j = if (j : ℕ) < i then 0 else w j := by
  simp only [killFirst, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem killFirst_comp (i : ℕ) (w : Fin n → ℂ) :
    killFirst n i (killFirst n (i + 1) w) = killFirst n (i + 1) w := by
  funext j
  simp only [killFirst_apply]
  split_ifs <;> first | rfl | omega

/-- The prime `𝔭_i = (x_0, …, x_{i-1})`, realised as the germs vanishing on `{z_0 = ⋯ = z_{i-1} = 0}`. -/
noncomputable def coordPrime (n i : ℕ) : PrimeSpectrum (holomorphicGerms n) :=
  ⟨vanishIdeal (killFirst n i), inferInstance⟩

theorem coordPrime_lt (i : ℕ) (hi : i < n) : coordPrime n i < coordPrime n (i + 1) := by
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  refine lt_of_le_of_ne (fun x hx ↦ ?_) fun h ↦ ?_
  · obtain ⟨F, hF, rfl⟩ := exists_rep x
    change mk F hF ∈ vanishIdeal (killFirst n i) at hx
    change mk F hF ∈ vanishIdeal (killFirst n (i + 1))
    rw [mem_vanishIdeal_mk] at hx ⊢
    have hπ : Tendsto (killFirst n (i + 1)) (𝓝 0) (𝓝 0) := by
      simpa using (killFirst n (i + 1)).continuous.tendsto 0
    have h2 : F ∘ killFirst n (i + 1) = (F ∘ killFirst n i) ∘ killFirst n (i + 1) := by
      funext w
      simp [killFirst_comp]
    rw [h2]
    exact hx.comp_tendsto hπ
  · have hmem : coord (⟨i, hi⟩ : Fin n) ∈ vanishIdeal (killFirst n (i + 1)) := by
      rw [coord, mem_vanishIdeal_mk]
      exact Eventually.of_forall fun w ↦ by simp [killFirst_apply]
    change coord (⟨i, hi⟩ : Fin n) ∈ (coordPrime n (i + 1)).asIdeal at hmem
    rw [← h] at hmem
    change coord (⟨i, hi⟩ : Fin n) ∈ vanishIdeal (killFirst n i) at hmem
    rw [coord, mem_vanishIdeal_mk] at hmem
    -- restrict to the `i`-th coordinate axis
    have hline : Tendsto (fun t : ℂ ↦ (Pi.single (⟨i, hi⟩ : Fin n) t : Fin n → ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using ((ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) ⟨i, hi⟩).continuous.tendsto 0)
    have h0 := hmem.comp_tendsto hline
    have : ∀ᶠ t : ℂ in 𝓝[≠] 0, False := by
      filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with t ht htne
      exact htne (by simpa [killFirst_apply] using ht)
    simpa using this.exists

/-- **Lower bound `n ≤ dim O_n`**, from the chain of primes
`0 = 𝔭_0 ⊊ 𝔭_1 ⊊ ⋯ ⊊ 𝔭_n = 𝔪`, `𝔭_i = (germs vanishing on {z_0 = ⋯ = z_{i-1} = 0})`. -/
theorem natCast_le_ringKrullDim : (n : WithBot ℕ∞) ≤ ringKrullDim (holomorphicGerms n) := by
  let p : LTSeries (PrimeSpectrum (holomorphicGerms n)) :=
    LTSeries.mk n (fun i ↦ coordPrime n i) (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      simpa using coordPrime_lt i i.isLt)
  exact Order.LTSeries.length_le_krullDim p

/-- The maximal ideal `(x_0, …, x_{n-1})` needs at most `n` generators (Hadamard's lemma). -/
theorem spanFinrank_maximalIdeal_le (n : ℕ) :
    (IsLocalRing.maximalIdeal (holomorphicGerms n)).spanFinrank ≤ n := by
  classical
  rw [maximalIdeal_eq_span_coord]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- **`dim O_n = n`**: `n ≤ dim` from the chain `𝔭_0 ⊊ ⋯ ⊊ 𝔭_n`, and `dim ≤ n` by Krull's height
theorem, `O_n` being Noetherian with maximal ideal generated by the `n` coordinates. -/
theorem ringKrullDim_eq (n : ℕ) : ringKrullDim (holomorphicGerms n) = n := by
  refine le_antisymm ?_ natCast_le_ringKrullDim
  have := isNoetherianRing n
  refine (ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_
  exact_mod_cast spanFinrank_maximalIdeal_le n

end R_136

/-- **`DIM_000001` for `RING_000136`**: the Krull dimension of `O_n` is `n`. -/
@[dart_ring_fact]
theorem R_136_krullDim_eq (prm : R_136.Param) : ringClassicalKrullDim (R_136 prm) = prm.n :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (R_136.ringKrullDim_eq prm.n)

/-- `RING_000136`: the Krull dimension of `O_n` is at least `n` (DaRT records `= n`). -/
theorem R_136_natCast_le_ringKrullDim (prm : R_136.Param) :
    (prm.n : WithBot ℕ∞) ≤ ringKrullDim (R_136 prm) :=
  R_136.natCast_le_ringKrullDim

/-! ## `DIM_000003` (cardinality): `#O_n = 𝔠` -/

namespace R_136

open Cardinal

/-- **Germs of eventually continuous functions are few.**  On a separable metric space, a set of
germs at `x₀` each represented by a function continuous on a neighbourhood of `x₀` has at most
`𝔠` elements: such a germ is determined by the radius `1/(N+1)` of a ball of continuity and the
function's values on a countable dense set. -/
theorem mk_le_continuum {E : Type} [MetricSpace E] [TopologicalSpace.SeparableSpace E] (x₀ : E)
    (S : Set (Germ (𝓝 x₀) ℂ))
    (hS : ∀ g ∈ S, ∃ f : E → ℂ, (∀ᶠ y in 𝓝 x₀, ContinuousAt f y) ∧ (↑f : Germ (𝓝 x₀) ℂ) = g) :
    #S ≤ 𝔠 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hrep : ∀ g : S, ∃ f : E → ℂ, ∃ N : ℕ,
      (∀ y ∈ Metric.ball x₀ (1 / (N + 1)), ContinuousAt f y) ∧ (↑f : Germ (𝓝 x₀) ℂ) = g := by
    intro g
    obtain ⟨f, hf, hfg⟩ := hS g.val g.property
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨f, N, fun y hy => hball y (Metric.ball_subset_ball hN.le hy), hfg⟩
  let f : S → E → ℂ := fun g => (hrep g).choose
  let N : S → ℕ := fun g => (hrep g).choose_spec.choose
  have hN : ∀ g, ∀ y ∈ Metric.ball x₀ (1 / (N g + 1)), ContinuousAt (f g) y := fun g =>
    (hrep g).choose_spec.choose_spec.1
  have hfg : ∀ g : S, (↑(f g) : Germ (𝓝 x₀) ℂ) = g := fun g => (hrep g).choose_spec.choose_spec.2
  have hinj : Function.Injective (fun g : S => (N g, fun d : D => f g d)) := by
    intro g g' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hN', hv⟩ := h
    refine Subtype.ext ?_
    rw [← hfg g, ← hfg g']
    refine Germ.coe_eq.mpr ?_
    set δ : ℝ := 1 / (N g + 1)
    have hδ : 0 < δ := by positivity
    have hcg : ∀ y ∈ Metric.ball x₀ δ, ContinuousAt (f g) y := hN g
    have hcg' : ∀ y ∈ Metric.ball x₀ δ, ContinuousAt (f g') y := by
      simp only [δ, hN']; exact hN g'
    have hEq : Set.EqOn (f g) (f g') (Metric.ball x₀ δ) := by
      refine Set.EqOn.of_subset_closure (s := Metric.ball x₀ δ ∩ D) ?_
        (fun y hy => (hcg y hy).continuousWithinAt) (fun y hy => (hcg' y hy).continuousWithinAt)
        Set.inter_subset_left (hDd.open_subset_closure_inter Metric.isOpen_ball)
      rintro y ⟨-, hy⟩
      exact congrFun hv ⟨y, hy⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy using hEq hy
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_prod, mk_arrow]
  simp only [mk_nat, mk_complex, lift_id]
  have hD : #D ≤ ℵ₀ := mk_le_aleph0_iff.mpr hDc.to_subtype
  have : 𝔠 ^ #D ≤ 𝔠 := (power_le_power_left continuum_ne_zero hD).trans
    continuum_power_aleph0.le
  exact mul_le_of_le aleph0_le_continuum aleph0_lt_continuum.le this

end R_136

/-- **`RING_000136` has cardinality `𝔠`** (`DIM_000003`).  A holomorphic germ is the germ of a
function continuous near `0`, hence determined by a radius and its values on a countable dense
subset of `ℂⁿ`, so `#O_n ≤ 𝔠`; the constants give `𝔠 ≤ #O_n`. -/
@[dart_ring_fact]
theorem R_136_card_eq (prm : R_136.Param) : Cardinal.mk (R_136 prm) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · refine R_136.mk_le_continuum (0 : Fin prm.n → ℂ) (holomorphicGerms prm.n) ?_
    rintro g ⟨f, hf, rfl⟩
    exact ⟨f, hf.eventually_analyticAt.mono fun y hy => hy.continuousAt, rfl⟩
  · rw [← Cardinal.mk_complex]
    refine Cardinal.mk_le_of_injective (f := fun c : ℂ =>
      (⟨((fun _ => c : (Fin prm.n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin prm.n → ℂ)) ℂ),
        ⟨fun _ => c, analyticAt_const, rfl⟩⟩ : holomorphicGerms prm.n)) ?_
    intro c d h
    exact (Germ.coe_eq.mp (congrArg Subtype.val h)).self_of_nhds

end DartLean
