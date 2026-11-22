module

public import DartLean.Slop.Rings.R_136.Def
public import Mathlib.Topology.Germ
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

/-! # Basic API for `R_136 = O_n`, the germs at `0 ∈ ℂⁿ` of holomorphic functions

All statements are about the underlying subring `holomorphicGerms n` (namespace `DartLean.R136`);
instances are transferred to `R_136 prm` at the end of this file.

* Representatives: `mk F hF` (germ of `F` with `hF : AnalyticAt ℂ F 0`), `exists_rep x`
  (`x = mk F hF`), `rep x` / `analyticAt_rep` / `mk_rep` (a chosen representative),
  `mk_eq_mk_iff` (`mk F = mk G ↔ F =ᶠ[𝓝 0] G`), `mk_eq_zero_iff`; ring operations are computed
  on representatives by `mk_add`/`mk_sub`/`mk_neg`/`mk_mul`/`mk_pow` (all `rfl`), `one_eq_mk`,
  `zero_eq_mk`, and `sum_mk` for finite sums.
* Evaluation: `eval n : O_n →+* ℂ` (`eval_mk`, `rep_zero_eq_eval`), `const n : ℂ →+* O_n`,
  `Algebra ℂ` via `const` (`algebraMap_eq`).
* Local ring: `isUnit_iff` (`IsUnit x ↔ eval n x ≠ 0`, via `AnalyticAt.inv`), `IsLocalRing`
  instance, `maximalIdeal_eq : 𝔪 = ker (eval n)`, `mem_maximalIdeal_iff`.
* Coordinates: `coord i = mk (fun z ↦ z i) _`, `coord_mem_maximalIdeal`.
* Domain: `eventuallyEq_zero_or_of_mul` (identity theorem on a ball) and the `IsDomain` instance.

Elsewhere: `P_65.lean` (`(x_0, x_1)` not principal, via linear parts at `0`), `P_174.lean`
(`O_n ⧸ (x_j)` not `𝔪`-adically precomplete: `∑ k! x_0^k`; also a reusable `lineIdeal`/`LineDiv`
"restriction to a coordinate axis vanishes to order `k`" and `𝔪^k ≤ lineIdeal i₀ k`),
`P_150.lean` (Henselian, via the analytic implicit function theorem
`ContDiffAt.implicitFunction` at smoothness `ω`), `Dimension.lean` (`vanishIdeal π` prime for a
linear `π`, the chain `coordPrime n i`, `n ≤ ringKrullDim`, and `ringKrullDim_eq`),
`Hadamard.lean` (`maximalIdeal_eq_span_coord : 𝔪 = (x_0, …, x_{n-1})`), `PowerSeries.lean`
(convergent `MvPowerSeries` ↔ analytic germs: `exists_series_of_analyticAt`, `analyticAt_ev`),
`Division.lean` (Weierstrass division, `exists_division`), `Noetherian.lean`
(`isNoetherianRing`, Rückert's basis theorem), `P_64_left_R_136` (`P_generated.lean`), `P_115_R_136` (`Properties.lean`; regular local).
`Derivations.lean` (`∂/∂zᵢ` as derivations, `partialDeriv`), `P_136_R_136` in `Properties.lean` (excellent, via
Matsumura's weak Jacobian condition, `DartLean/Slop/CommutativeAlgebra/WeakJacobianCondition.lean`). -/


open Filter Topology

namespace DartLean

namespace R_136

variable {n : ℕ}

/-- The germ of a function analytic at the origin, as an element of `holomorphicGerms n`. -/
noncomputable def mk (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) : holomorphicGerms n :=
  ⟨(↑f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ), f, hf, rfl⟩

@[simp] theorem coe_mk (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    ((mk f hf : holomorphicGerms n) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ↑f := rfl

/-- Every element of `holomorphicGerms n` has a representative analytic at the origin. -/
theorem exists_rep (x : holomorphicGerms n) :
    ∃ (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0), x = mk f hf := by
  obtain ⟨f, hf, hx⟩ := x.property
  exact ⟨f, hf, Subtype.ext hx.symm⟩

/-- A chosen representative of a germ, analytic at the origin. -/
noncomputable def rep (x : holomorphicGerms n) : (Fin n → ℂ) → ℂ := (exists_rep x).choose

theorem analyticAt_rep (x : holomorphicGerms n) : AnalyticAt ℂ (rep x) 0 :=
  (exists_rep x).choose_spec.choose

theorem mk_rep (x : holomorphicGerms n) : mk (rep x) (analyticAt_rep x) = x :=
  (exists_rep x).choose_spec.choose_spec.symm

theorem mk_eq_mk_iff {f g : (Fin n → ℂ) → ℂ} {hf : AnalyticAt ℂ f 0} {hg : AnalyticAt ℂ g 0} :
    mk f hf = mk g hg ↔ f =ᶠ[𝓝 0] g := by
  rw [Subtype.ext_iff, coe_mk, coe_mk, Germ.coe_eq]

theorem mk_eq_zero_iff {f : (Fin n → ℂ) → ℂ} {hf : AnalyticAt ℂ f 0} :
    mk f hf = 0 ↔ f =ᶠ[𝓝 0] 0 :=
  mk_eq_mk_iff (hg := analyticAt_const)

@[simp] theorem mk_add {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mk f hf + mk g hg = mk (f + g) (hf.add hg) := rfl

@[simp] theorem mk_mul {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mk f hf * mk g hg = mk (f * g) (hf.mul hg) := rfl

@[simp] theorem mk_sub {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mk f hf - mk g hg = mk (f - g) (hf.sub hg) := rfl

@[simp] theorem mk_neg {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    -mk f hf = mk (-f) hf.neg := rfl

@[simp] theorem mk_pow {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    mk f hf ^ k = mk (f ^ k) (hf.pow k) := rfl

theorem sum_mk {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℂ) → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) 0) :
    ∑ i ∈ s, mk (F i) (hF i) =
      mk (fun z ↦ ∑ i ∈ s, F i z) (Finset.analyticAt_fun_sum s fun i _ ↦ hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, mk_add, mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp [Finset.sum_insert ha]

theorem one_eq_mk : (1 : holomorphicGerms n) = mk 1 analyticAt_const := rfl

theorem zero_eq_mk : (0 : holomorphicGerms n) = mk 0 analyticAt_const := rfl

/-! ### Evaluation at the origin -/

/-- Evaluation at the origin, `O_n → ℂ`. -/
noncomputable def eval (n : ℕ) : holomorphicGerms n →+* ℂ :=
  Germ.valueRingHom.comp (holomorphicGerms n).subtype

@[simp] theorem eval_mk (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) : eval n (mk f hf) = f 0 :=
  rfl

theorem rep_zero_eq_eval (x : holomorphicGerms n) : rep x 0 = eval n x := by
  conv_rhs => rw [← mk_rep x]
  rfl

/-- The constant germs, `ℂ → O_n`. -/
noncomputable def const (n : ℕ) : ℂ →+* holomorphicGerms n where
  toFun c := mk (fun _ ↦ c) analyticAt_const
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem const_apply (c : ℂ) : const n c = mk (fun _ ↦ c) analyticAt_const := rfl

@[simp] theorem eval_const (c : ℂ) : eval n (const n c) = c := rfl

theorem eval_surjective : Function.Surjective (eval n) := fun c ↦ ⟨const n c, rfl⟩

/-- `O_n` is a `ℂ`-algebra via the constant germs. -/
noncomputable instance : Algebra ℂ (holomorphicGerms n) := (const n).toAlgebra

theorem algebraMap_eq : algebraMap ℂ (holomorphicGerms n) = const n := rfl

/-! ### Units and the local ring structure -/

/-- A germ is a unit iff its value at the origin is nonzero. -/
theorem isUnit_iff {x : holomorphicGerms n} : IsUnit x ↔ eval n x ≠ 0 := by
  constructor
  · intro hx h0
    have := hx.map (eval n)
    rw [h0] at this
    exact not_isUnit_zero this
  · intro hx
    obtain ⟨f, hf, rfl⟩ := exists_rep x
    rw [eval_mk] at hx
    refine IsUnit.of_mul_eq_one (mk f⁻¹ (hf.inv hx)) ?_
    rw [mk_mul, one_eq_mk, mk_eq_mk_iff]
    filter_upwards [hf.continuousAt.eventually_ne hx] with z hz
    simp [hz]

instance : IsLocalRing (holomorphicGerms n) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    simp only [isUnit_iff, map_sub, map_one]
    by_cases h : eval n a = 0
    · right; simp [h]
    · left; exact h

theorem maximalIdeal_eq : IsLocalRing.maximalIdeal (holomorphicGerms n) = RingHom.ker (eval n) := by
  ext x
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]

theorem mem_maximalIdeal_iff {x : holomorphicGerms n} :
    x ∈ IsLocalRing.maximalIdeal (holomorphicGerms n) ↔ eval n x = 0 := by
  rw [maximalIdeal_eq, RingHom.mem_ker]

/-! ### Coordinates -/

/-- The coordinate germ `x_i`. -/
noncomputable def coord (i : Fin n) : holomorphicGerms n :=
  mk (fun z ↦ z i) (show AnalyticAt ℂ (fun z : Fin n → ℂ ↦ z i) 0 from
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0)

@[simp] theorem eval_coord (i : Fin n) : eval n (coord i) = 0 := rfl

theorem coord_mem_maximalIdeal (i : Fin n) :
    coord i ∈ IsLocalRing.maximalIdeal (holomorphicGerms n) :=
  mem_maximalIdeal_iff.mpr rfl

/-! ### The identity theorem: `O_n` is a domain -/

/-- The identity theorem, germ form: if `f g` are analytic at the origin and `f * g` vanishes
near the origin, then `f` or `g` vanishes near the origin. -/
theorem eventuallyEq_zero_or_of_mul {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hfg : f * g =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 0] 0 ∨ g =ᶠ[𝓝 0] 0 := by
  by_contra! h
  obtain ⟨hf0, hg0⟩ := h
  obtain ⟨r₁, hr₁, hf₁⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hg₂⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hfg₃⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  set ρ := min r₁ (min r₂ r₃)
  have hρ : 0 < ρ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hB : Metric.ball (0 : Fin n → ℂ) ρ ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hρ
  obtain ⟨z, hfz, hz⟩ := ((Filter.not_eventually.mp hf0).and_eventually hB).exists
  have hz₁ : z ∈ Metric.ball (0 : Fin n → ℂ) r₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hz
  have hgz : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [(hf₁ z hz₁).continuousAt.eventually_ne hfz,
      Metric.isOpen_ball.mem_nhds hz] with w hw hwB
    have hw3 : w ∈ Metric.ball (0 : Fin n → ℂ) r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hwB
    have := hfg₃ w hw3
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    simpa using this.resolve_left hw
  have hgB : AnalyticOnNhd ℂ g (Metric.ball 0 ρ) := hg₂.mono
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have := hgB.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hz hgz
  exact hg0 (Filter.mem_of_superset hB this)

instance : IsDomain (holomorphicGerms n) := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_rep a
  obtain ⟨g, hg, rfl⟩ := exists_rep b
  rw [mk_mul, mk_eq_zero_iff] at hab
  simpa only [mk_eq_zero_iff] using eventuallyEq_zero_or_of_mul hf hg hab

end R_136

instance (prm : R_136.Param) : IsLocalRing (R_136 prm) :=
  inferInstanceAs (IsLocalRing (holomorphicGerms prm.n))

instance (prm : R_136.Param) : IsDomain (R_136 prm) :=
  inferInstanceAs (IsDomain (holomorphicGerms prm.n))

noncomputable instance (prm : R_136.Param) : Algebra ℂ (R_136 prm) :=
  inferInstanceAs (Algebra ℂ (holomorphicGerms prm.n))

end DartLean
