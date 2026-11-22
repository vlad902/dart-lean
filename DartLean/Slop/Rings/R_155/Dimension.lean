module

public import DartLean.Slop.Rings.R_155.Def
public import DartLean.Slop.Dimension.MinimalPrimeChainTop
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality
public import DartLean.Slop.Dimension.PrincipalIdealNotFlat
public import DartLean.Slop.Rings.R_155.P_generated

@[expose] public section

open Cardinal Filter Topology
open scoped ContDiff

namespace DartLean

namespace R_155

/-- A function smooth near `0` is continuous on a ball `(-1/(N+1), 1/(N+1))`. -/
theorem exists_continuousAt {f : ℝ → ℝ} (hf : SmoothNear0 f) :
    ∃ N : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) (1 / (N + 1)), ContinuousAt f y := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_continuousAt
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun y hy => hball y (Metric.ball_subset_ball hN.le hy)⟩

/-- Two functions continuous on a ball around `0` and agreeing on the rationals have the same
germ at `0`. -/
theorem germ_eq_of_eqOn_rat {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ y ∈ Metric.ball (0 : ℝ) δ, ContinuousAt f y)
    (hg : ∀ y ∈ Metric.ball (0 : ℝ) δ, ContinuousAt g y) (h : ∀ q : ℚ, f q = g q) :
    (↑f : Germ (𝓝 (0 : ℝ)) ℝ) = ↑g := by
  refine Germ.coe_eq.mpr ?_
  have hEq : Set.EqOn f g (Metric.ball (0 : ℝ) δ) := by
    refine Set.EqOn.of_subset_closure (s := Metric.ball (0 : ℝ) δ ∩ Set.range ((↑) : ℚ → ℝ))
      ?_ (fun y hy => (hf y hy).continuousWithinAt) (fun y hy => (hg y hy).continuousWithinAt)
      Set.inter_subset_left
      (Rat.denseRange_cast.open_subset_closure_inter Metric.isOpen_ball)
    rintro _ ⟨-, q, rfl⟩
    exact h q
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy using hEq hy

end R_155

/-- **`RING_000155` has cardinality `𝔠`** (`DIM_000003`).  A smooth germ at `0` is the germ of a
function continuous on some ball `(-1/(N+1), 1/(N+1))`, hence is determined by `N` and the
function's values on `ℚ`: `#R_155 ≤ ℵ₀ · 𝔠 ^ ℵ₀ = 𝔠`.  The constants give `𝔠 ≤ #R_155`. -/
@[dart_ring_fact]
theorem R_155_card_eq : Cardinal.mk R_155 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hrep := fun x : ↥germSmooth => germSmooth_exists_rep x
    let f : ↥germSmooth → ℝ → ℝ := fun x => (hrep x).choose
    have hf : ∀ x, SmoothNear0 (f x) := fun x => (hrep x).choose_spec.1
    have hfx : ∀ x : ↥germSmooth, (x : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(f x) := fun x =>
      (hrep x).choose_spec.2
    let N : ↥germSmooth → ℕ := fun x => (R_155.exists_continuousAt (hf x)).choose
    have hN := fun x => (R_155.exists_continuousAt (hf x)).choose_spec
    have hinj : Function.Injective (fun x : ↥germSmooth => (N x, fun q : ℚ => f x q)) := by
      intro x x' hxx
      simp only [Prod.mk.injEq] at hxx
      obtain ⟨hN', hv⟩ := hxx
      refine Subtype.ext ?_
      rw [hfx x, hfx x']
      refine R_155.germ_eq_of_eqOn_rat (δ := 1 / (N x + 1)) (by positivity) (hN x) ?_
        (congrFun hv)
      rw [hN']
      exact hN x'
    refine (mk_le_of_injective hinj).trans ?_
    rw [mk_prod, mk_arrow]
    simp only [mk_nat, mk_real, Cardinal.mkRat, lift_id, continuum_power_aleph0]
    exact mul_le_of_le aleph0_le_continuum aleph0_lt_continuum.le le_rfl
  · rw [← mk_real]
    refine mk_le_of_injective (f := fun c : ℝ => gmk (fun _ => c) (SmoothNear0.const c)) ?_
    intro c d h
    have := Germ.coe_eq.mp (congrArg Subtype.val h)
    exact this.self_of_nhds

namespace R_155

open R_155.Coherent

theorem gmk_eq_zero_iff {f : ℝ → ℝ} (hf : SmoothNear0 f) :
    gmk f hf = 0 ↔ ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0 := by
  rw [Subtype.ext_iff, coe_gmk, germSmooth_zero_def, Germ.coe_eq]
  rfl

/-- **Smooth germs have flat roots**: for `f` smooth near `0`, `g = e(f²)` (`e = expNegInvGlue`) is
smooth, vanishes exactly where `f` does, and `e(s) = s ^ (n+1) · u(s)` with `u` smooth gives
`f ^ (n+1) ∣ g`. -/
theorem hasFlatRoots : MinPrimeChain.HasFlatRoots R_155 := by
  intro f
  obtain ⟨f₀, hf, hx⟩ := germSmooth_exists_rep f
  obtain rfl : f = gmk f₀ hf := Subtype.ext hx
  have hg : SmoothNear0 (expNegInvGlue ∘ (f₀ * f₀)) :=
    (hf.mul hf).contDiff_comp (expNegInvGlue.contDiff (n := ⊤))
  refine ⟨gmk _ hg, fun y hy => ?_, fun n => ?_⟩
  · obtain ⟨y₀, hy₀, hyx⟩ := germSmooth_exists_rep y
    obtain rfl : y = gmk y₀ hy₀ := Subtype.ext hyx
    change gmk f₀ hf * gmk y₀ hy₀ = 0
    change gmk _ hg * gmk y₀ hy₀ = 0 at hy
    rw [gmk_mul'] at hy ⊢
    rw [gmk_eq_zero_iff] at hy ⊢
    filter_upwards [hy] with t ht
    simp only [Pi.mul_apply, Function.comp_apply, mul_eq_zero] at ht ⊢
    refine ht.imp (fun h => ?_) id
    rw [expNegInvGlue.zero_iff_nonpos] at h
    nlinarith [mul_self_nonneg (f₀ t)]
  · set u : ℝ → ℝ := fun s => (Polynomial.X ^ (n + 1) : Polynomial ℝ).eval s⁻¹ * expNegInvGlue s
    have hu : ContDiff ℝ ∞ u := expNegInvGlue.contDiff_polynomial_eval_inv_mul _
    have he : ∀ s, expNegInvGlue s = s ^ (n + 1) * u s := by
      intro s
      simp only [u, Polynomial.eval_pow, Polynomial.eval_X]
      rcases eq_or_ne s 0 with rfl | hs
      · simp [expNegInvGlue.zero]
      · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul]
    have hw : SmoothNear0 (f₀ ^ (n + 1) * (u ∘ (f₀ * f₀))) :=
      (hf.pow _).mul ((hf.mul hf).contDiff_comp hu)
    refine ⟨gmk _ hw, ?_⟩
    have hpow : gmk f₀ hf ^ (n + 1) = gmk (f₀ ^ (n + 1)) (hf.pow _) := by
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_pow, coe_gmk, coe_gmk, Germ.coe_pow]
    rw [hpow, gmk_mul']
    refine Subtype.ext ?_
    simp only [coe_gmk]
    congr 1
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, he]
    ring

end R_155

/-- **`DIM_000001` for `RING_000155`: Krull dimension `∞`.**  The maximal ideal contains the
nonzerodivisor `x`, so it is not a minimal prime and some minimal prime `P` lies strictly below
it.  Smooth germs have flat roots (`g = e(f²)`, `R_155.hasFlatRoots`), so — exactly as in
`C(X, ℝ)` (Gillman–Jerison 14.8–14.9) — no prime covers `P`, and there is an infinite descending
chain of primes between `P` and the maximal ideal. -/
@[dart_ring_fact]
theorem R_155_krullDim_eq : ringClassicalKrullDim R_155 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  set M := IsLocalRing.maximalIdeal R_155
  obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ M)
  refine MinPrimeChain.ringKrullDim_eq_top_of_minimalPrimes_lt R_155.hasFlatRoots hP
    inferInstance (lt_of_le_of_ne hPM fun h => ?_)
  have hx : germX ∈ P := h ▸ R_155.Coherent.germX_mem_maximalIdeal
  obtain ⟨y, hyP, hxy⟩ := CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes hP hx
  exact hyP (germX_mul_eq_zero hxy ▸ P.zero_mem)

/-- **`DIM_000005` lower bound for `RING_000155`: `w.gl.dim C^∞_0(ℝ) ≥ 2`.**  The germ ring is
local and has the zero-divisor pair `f g = 0` (`f = e^{−1/x}` on `x > 0`, `g(x) = f(−x)`), so the
principal ideal `(g)` is not flat (`PrincipalNotFlat.two_le_weakGlobalDim_of_isLocalRing`).  The
exact value is open (no upper bound is known to us). -/
theorem two_le_weakGlobalDim_R_155 : 2 ≤ weakGlobalDim R_155 := by
  have : IsLocalRing R_155 := P_23_R_155
  exact PrincipalNotFlat.two_le_weakGlobalDim_of_isLocalRing R_155.Domain.gmk_mul_eq_zero
    R_155.Domain.gmk_fR_ne_zero R_155.Domain.gmk_gR_ne_zero

end DartLean
