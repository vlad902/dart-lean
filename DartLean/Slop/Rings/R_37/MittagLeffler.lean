module

public import DartLean.Slop.Rings.R_37.EntireFunctions
public import DartLean.Slop.Rings.R_37.WeierstrassProduct
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

@[expose] public section

namespace DartLean

open Filter Metric Set Topology

namespace R_37

/-! ### Four analytic tools -/

/-- **Weierstrass `M`-test for entire functions.**  A series of entire functions that is
dominated, on every ball centred at the origin and for all but finitely many indices, by a fixed
summable sequence, has entire sum. -/
theorem differentiable_tsum_of_eventually_norm_le {c : ℕ → ℂ → ℂ}
    (hc : ∀ n, Differentiable ℂ (c n))
    (hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖c n z‖ ≤ u n) :
    Differentiable ℂ fun z => ∑' n, c n z := by
  rw [← differentiableOn_univ]
  refine SummableLocallyUniformlyOn.differentiableOn isOpen_univ ?_
    (fun n r _ => (hc n).differentiableAt)
  refine SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_univ ?_
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨u, hu, hbd⟩ := hb R
  refine ⟨u, hu, ?_⟩
  filter_upwards [hbd] with n hn k hk
  exact hn k (by simpa [mem_closedBall, dist_zero_right] using hR hk)

/-- **Maximum modulus principle**, in the form used below: an entire function is bounded on the
closed disc of radius `r` by its bound on the circle of radius `r`. -/
theorem norm_le_of_forall_norm_eq_le {V : ℂ → ℂ} (hV : Differentiable ℂ V) {r C : ℝ}
    (hr : 0 < r) (hC : ∀ z : ℂ, ‖z‖ = r → ‖V z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖V z‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r)
    isBounded_ball hV.diffContOnCl ?_ ?_
  · intro w hw
    rw [frontier_ball (0 : ℂ) hr.ne'] at hw
    exact hC w (by simpa [mem_sphere_iff_norm] using hw)
  · rw [closure_ball (0 : ℂ) hr.ne']
    simpa [mem_closedBall, dist_zero_right] using hz

/-- **Taylor approximation to prescribed order.**  If `ψ` is analytic at `ω` then for every `k`
there is an *entire* function `T` (a Taylor polynomial) with `ψ - T` vanishing to order at
least `k` at `ω`. -/
theorem exists_entire_sub_analyticOrderAt_ge {ψ : ℂ → ℂ} {ω : ℂ} (hψ : AnalyticAt ℂ ψ ω) (k : ℕ) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ (k : ℕ∞) ≤ analyticOrderAt (fun z => ψ z - T z) ω := by
  have hshift : AnalyticAt ℂ (fun y : ℂ => ω + y) 0 := by fun_prop
  have hφ : AnalyticAt ℂ (fun y : ℂ => ψ (ω + y)) 0 := by
    have := AnalyticAt.comp (g := ψ) (f := fun y : ℂ => ω + y) (x := 0) (by simpa using hψ) hshift
    simpa [Function.comp_def] using this
  obtain ⟨F, hF, hFe⟩ := hφ.exists_eventuallyEq_sum_add_pow_mul k
  set d : ℕ → ℂ := fun i => iteratedDeriv i (fun y : ℂ => ψ (ω + y)) 0 with hd
  set T : ℂ → ℂ := fun z => ∑ i ∈ Finset.range k, ((z - ω) ^ i / (i.factorial : ℂ)) • d i with hT
  have hTd : Differentiable ℂ T := by
    refine Differentiable.fun_sum fun i _ => ?_
    simp only [smul_eq_mul]
    fun_prop
  refine ⟨T, hTd, ?_⟩
  have hsub : AnalyticAt ℂ (fun z => ψ z - T z) ω := hψ.fun_sub (hTd.analyticAt ω)
  rw [natCast_le_analyticOrderAt hsub]
  refine ⟨fun z => F (z - ω), ?_, ?_⟩
  · have hshift' : AnalyticAt ℂ (fun z : ℂ => z - ω) ω := by fun_prop
    have := AnalyticAt.comp (g := F) (f := fun z : ℂ => z - ω) (x := ω) (by simpa using hF) hshift'
    simpa [Function.comp_def] using this
  · have htend : Tendsto (fun z : ℂ => z - ω) (𝓝 ω) (𝓝 0) := by
      have : Tendsto (fun z : ℂ => z - ω) (𝓝 ω) (𝓝 (ω - ω)) :=
        (continuous_id.sub continuous_const).tendsto ω
      simpa using this
    filter_upwards [htend.eventually hFe] with z hz
    simp only [add_sub_cancel] at hz
    rw [hz, hT]
    simp [hd]

/-- **Uniform polynomial approximation on half a disc.**  A function holomorphic on the ball of
radius `r` around the origin is uniformly approximated, to any accuracy, on the closed ball of
radius `r/2` by an entire function (a Taylor partial sum). -/
theorem exists_entire_approx {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball 0 r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, ‖z‖ ≤ r / 2 → ‖h z - q z‖ ≤ ε := by
  set R : NNReal := ⟨3 * r / 4, by positivity⟩ with hR
  have hRc : (R : ℝ) = 3 * r / 4 := rfl
  have hR0 : (0 : ℝ) < (R : ℝ) := by rw [hRc]; positivity
  have hsub : closedBall (0 : ℂ) (R : ℝ) ⊆ ball 0 r := by
    refine closedBall_subset_ball ?_
    rw [hRc]
    linarith
  have hp := (hh.mono hsub).hasFPowerSeriesOnBall (c := (0 : ℂ)) (R := R) (by exact_mod_cast hR0)
  set r' : NNReal := ⟨5 * r / 8, by positivity⟩ with hr'
  have hr'c : (r' : ℝ) = 5 * r / 8 := rfl
  have hlt : ((r' : NNReal) : ENNReal) < (R : ENNReal) := by
    refine ENNReal.coe_lt_coe.mpr ?_
    refine (NNReal.coe_lt_coe (r₁ := r')).mp ?_
    rw [hr'c, hRc]
    linarith
  have hu := hp.tendstoUniformlyOn hlt
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := ((hu ε hε).and (eventually_ge_atTop 0)).exists
  set p := cauchyPowerSeries h 0 R with hpdef
  refine ⟨fun z => ∑ i ∈ Finset.range N, z ^ i • p.coeff i, by fun_prop, ?_⟩
  intro z hz
  have hzmem : z ∈ ball (0 : ℂ) (r' : ℝ) := by
    simp only [mem_ball, dist_zero_right]
    rw [hr'c]
    calc ‖z‖ ≤ r / 2 := hz
      _ < 5 * r / 8 := by linarith
  have := hN.1 z hzmem
  rw [Complex.dist_eq] at this
  have heq : p.partialSum N z = ∑ i ∈ Finset.range N, z ^ i • p.coeff i := by
    simp [FormalMultilinearSeries.partialSum]
  rw [heq] at this
  simpa using this.le

/-- **Divisibility passes to the tail of a locally uniformly convergent series.**  If all terms
but the `m`-th of an entire series vanish to order `≥ κ` at `ω`, then so does the sum minus the
`m`-th term.

The proof divides each term by `(· - ω) ^ κ`; the quotients satisfy the *same* bounds — this is
the maximum modulus principle, applied on a circle far enough out that `‖z - ω‖ ≥ 1` — so their
sum is again entire, and it exhibits the required factor. -/
theorem natCast_le_analyticOrderAt_tsum_sub {c : ℕ → ℂ → ℂ} (hc : ∀ n, Differentiable ℂ (c n))
    (hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖c n z‖ ≤ u n)
    {ω : ℂ} {κ m : ℕ} (hdvd : ∀ n, n ≠ m → (κ : ℕ∞) ≤ analyticOrderAt (c n) ω) :
    (κ : ℕ∞) ≤ analyticOrderAt (fun z => (∑' n, c n z) - c m z) ω := by
  classical
  have hb' : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖c n z‖ ≤ u n := by
    intro R
    obtain ⟨u, hu, _, hev⟩ := hb R
    exact ⟨u, hu, hev⟩
  have hsum : ∀ z : ℂ, Summable fun n => c n z := by
    intro z
    obtain ⟨u, hu, -, hev⟩ := hb ‖z‖
    exact Summable.of_norm_bounded_eventually hu
      (by filter_upwards [hev] with n hn using hn z le_rfl)
  -- Divide every term but the `m`-th by `(· - ω) ^ κ`.
  have hex : ∀ n, ∃ V : ℂ → ℂ, Differentiable ℂ V ∧
      ∀ z, (if n = m then (0 : ℂ) else c n z) = (z - ω) ^ κ * V z := by
    intro n
    by_cases hnm : n = m
    · exact ⟨0, differentiable_const 0, by simp [hnm]⟩
    · have hle : ∀ ζ : ℂ, analyticOrderAt (fun z : ℂ => (z - ω) ^ κ) ζ
          ≤ analyticOrderAt (c n) ζ := by
        intro ζ
        rw [analyticOrderAt_sub_const_pow]
        by_cases hz : ζ = ω
        · subst hz; simpa using hdvd n hnm
        · simp [hz]
      obtain ⟨V, hVd, hVe⟩ := R_37.exists_mul_of_analyticOrderAt_le (f := c n)
        (g := fun z => (z - ω) ^ κ) (hc n) (by fun_prop) ⟨ω + 1, by simp⟩ hle
      refine ⟨V, hVd, fun z => ?_⟩
      rw [ite_eq_right hnm]
      simpa using congrFun hVe z
  choose V hVd hVe using hex
  -- The quotients obey the same bounds, by the maximum modulus principle.
  have hVb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖V n z‖ ≤ u n := by
    intro R
    set R' : ℝ := max R 0 + ‖ω‖ + 1 with hR'
    have hmax : (0 : ℝ) ≤ max R 0 := le_max_right R 0
    have hR'0 : 0 < R' := by rw [hR']; positivity
    obtain ⟨u, hu, hu0, hev⟩ := hb R'
    refine ⟨u, hu, ?_⟩
    filter_upwards [hev] with n hn z hz
    refine norm_le_of_forall_norm_eq_le (hVd n) hR'0 (fun y hy => ?_)
      (hz.trans (by rw [hR']; linarith [le_max_left R 0, norm_nonneg ω]))
    have hy1 : (1 : ℝ) ≤ ‖y - ω‖ := by
      have h := norm_sub_norm_le y ω
      rw [hy, hR'] at h
      linarith
    have hpow : (1 : ℝ) ≤ ‖(y - ω) ^ κ‖ := by
      rw [norm_pow]
      exact one_le_pow₀ hy1
    have h2 := hVe n y
    have h3 : ‖(y - ω) ^ κ‖ * ‖V n y‖ ≤ u n := by
      rw [← norm_mul, ← h2]
      by_cases hnm : n = m
      · simpa [hnm] using hu0 n
      · simpa [hnm] using hn y (le_of_eq hy)
    calc ‖V n y‖ = 1 * ‖V n y‖ := (one_mul _).symm
      _ ≤ ‖(y - ω) ^ κ‖ * ‖V n y‖ := by
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ u n := h3
  have hHd : Differentiable ℂ fun z => ∑' n, V n z :=
    differentiable_tsum_of_eventually_norm_le hVd hVb
  have key : ∀ z, (∑' n, c n z) - c m z = (z - ω) ^ κ * ∑' n, V n z := by
    intro z
    rw [(hsum z).tsum_eq_add_tsum_ite m, add_sub_cancel_left, ← tsum_mul_left]
    exact tsum_congr fun n => hVe n z
  have hdiff : Differentiable ℂ fun z => (∑' n, c n z) - c m z :=
    (differentiable_tsum_of_eventually_norm_le hc hb').sub (hc m)
  rw [natCast_le_analyticOrderAt (hdiff.analyticAt ω)]
  exact ⟨_, hHd.analyticAt ω, Eventually.of_forall fun z => by
    rw [key z]; simp [smul_eq_mul]⟩

/-! ### The Mittag-Leffler / interpolation theorem -/

/--
**Mittag-Leffler interpolation: the ring of entire functions surjects onto its jets.**

Let `F ≠ 0` be entire and let `ψ` assign to every zero `ζ` of `F` a function analytic at `ζ`.
Then there is a single *entire* `T` that agrees with each prescribed germ to the order of `F`:
`analyticOrderAt F ζ ≤ analyticOrderAt (T - ψ ζ) ζ` for every `ζ`.  Equivalently, the natural map
from the entire functions to `∏ ℂ⟦w⟧ / (w ^ (ord_ζ F))` is surjective.

Construction: enumerate the zeros of `F` (padded by `ℕ ⊆ ℂ`, so that the enumeration exists even
when `F` has finitely many zeros) as an injective sequence `w n` with `‖w n‖ → ∞`, let `k n` be
the order of `F` at `w n` and `Fd n = F / (· - w n) ^ (k n)`.  Let `T n` be the Taylor polynomial
of `ψ (w n) / Fd n` at `w n` to order `k n` (legitimate: `Fd n (w n) ≠ 0`); then `Fd n * T n` is
an entire function congruent to `ψ (w n)` modulo `(· - w n) ^ (k n)` and divisible by
`(· - w j) ^ (k j)` for every `j ≠ n`, so the partial sums `∑_{n < N} Fd n * T n` solve the
interpolation problem at `w 0, …, w (N-1)`.  That series need not converge, so, following
Mittag-Leffler, each term is corrected by `F * Q n`, where `Q n` is a Taylor polynomial at the
origin of the *principal part* `P n = T n / (· - w n) ^ (k n)` accurate to `2 ^ (-n)` on
`‖z‖ ≤ ‖w n‖ / 2`.  Each correction is divisible by `F`, hence changes nothing modulo any
`(· - w j) ^ (k j)`, and `c n = Fd n * T n - F * Q n = F * (P n - Q n)` is now uniformly
`O(2 ^ (-n))` on compacta.
-/
theorem exists_entire_interp {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : ∃ z, F z ≠ 0)
    (ψ : ℂ → ℂ → ℂ) (hψ : ∀ ζ, F ζ = 0 → AnalyticAt ℂ (ψ ζ) ζ) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
      ∀ ζ, analyticOrderAt F ζ ≤ analyticOrderAt (fun z => T z - ψ ζ z) ζ := by
  classical
  have hFord : ∀ ζ, analyticOrderAt F ζ ≠ ⊤ := R_37.analyticOrderAt_ne_top hF hF0
  -- ### The sample points: the zeros of `F`, padded by `ℕ ⊆ ℂ` so the set is infinite.
  have hSloc : ∀ R : ℝ, (({z | F z = 0} ∪ Set.range (fun n : ℕ => (n : ℂ)))
      ∩ closedBall 0 R).Finite := by
    intro R
    rw [Set.union_inter_distrib_right]
    refine (R_37.finite_zeros_inter_closedBall hF hF0 R).union ?_
    have hsub : (Set.range (fun n : ℕ => (n : ℂ)) ∩ closedBall 0 R)
        ⊆ (fun n : ℕ => (n : ℂ)) '' (Set.Iic ⌊R⌋₊) := by
      rintro z ⟨⟨n, rfl⟩, hz⟩
      refine ⟨n, ?_, rfl⟩
      simp only [Set.mem_Iic]
      have : (n : ℝ) ≤ R := by
        simpa [mem_closedBall, dist_zero_right, Complex.norm_natCast] using hz
      exact Nat.le_floor (by exact_mod_cast this)
    exact ((Set.finite_Iic _).image _).subset hsub
  have hSinf : ({z | F z = 0} ∪ Set.range (fun n : ℕ => (n : ℂ))).Infinite :=
    (Set.infinite_range_of_injective (fun a b h => by exact_mod_cast h)).mono Set.subset_union_right
  obtain ⟨w, hwinj, hwrange, hwtend⟩ := exists_enum_of_locallyFinite hSloc hSinf
  have hzero_mem : ∀ ζ, F ζ = 0 → ∃ n, w n = ζ := by
    intro ζ hζ
    have hmem : ζ ∈ {z | F z = 0} ∪ Set.range (fun n : ℕ => (n : ℂ)) := Or.inl hζ
    rw [← hwrange] at hmem
    exact hmem
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ → ℕ, ∀ n, (k n : ℕ∞) = analyticOrderAt F (w n) :=
    ⟨fun n => analyticOrderNatAt F (w n), fun n => Nat.cast_analyticOrderNatAt (hFord (w n))⟩
  -- ### The cofactors `Fd n = F / (· - w n) ^ (k n)`.
  have hFdex : ∀ n, ∃ V : ℂ → ℂ, Differentiable ℂ V ∧ ∀ z, F z = (z - w n) ^ (k n) * V z := by
    intro n
    have hle : ∀ ζ, analyticOrderAt (fun z : ℂ => (z - w n) ^ (k n)) ζ
        ≤ analyticOrderAt F ζ := by
      intro ζ
      rw [analyticOrderAt_sub_const_pow]
      by_cases hz : ζ = w n
      · subst hz; rw [ite_eq_left rfl]; exact le_of_eq (hkdef n)
      · simp [hz]
    obtain ⟨V, hVd, hVe⟩ := R_37.exists_mul_of_analyticOrderAt_le hF (by fun_prop)
      ⟨w n + 1, by simp⟩ hle
    exact ⟨V, hVd, fun z => by simpa using congrFun hVe z⟩
  choose Fd hFdd hFde using hFdex
  have hFdord : ∀ n ζ, ζ ≠ w n → analyticOrderAt (Fd n) ζ = analyticOrderAt F ζ := by
    intro n ζ hζ
    have hFeq : F = (fun z : ℂ => (z - w n) ^ (k n)) * Fd n :=
      funext fun z => by simpa using hFde n z
    rw [hFeq, R_37.analyticOrderAt_mul (by fun_prop) (hFdd n) ζ, analyticOrderAt_sub_const_pow,
      ite_eq_right hζ, zero_add]
  have hFdne : ∀ n, Fd n (w n) ≠ 0 := by
    intro n hzero
    have hFeq : F = (fun z : ℂ => (z - w n) ^ (k n)) * Fd n :=
      funext fun z => by simpa using hFde n z
    have h1 : analyticOrderAt F (w n) = (k n : ℕ∞) + analyticOrderAt (Fd n) (w n) := by
      rw [hFeq, R_37.analyticOrderAt_mul (by fun_prop) (hFdd n) (w n),
        analyticOrderAt_sub_const_pow, ite_eq_left rfl]
    have h2 : (1 : ℕ∞) ≤ analyticOrderAt (Fd n) (w n) := by
      rw [Order.one_le_iff_ne_zero]
      exact analyticOrderAt_ne_zero.mpr ⟨(hFdd n).analyticAt _, hzero⟩
    have h3 : (k n : ℕ∞) + 1 ≤ analyticOrderAt F (w n) := by
      rw [h1]; gcongr
    rw [← hkdef n] at h3
    have h4 : (k n + 1 : ℕ) ≤ k n := by exact_mod_cast h3
    omega
  -- ### The Taylor polynomials `T n` and the convergence-forcing corrections `Q n`.
  have hTQ : ∀ n, ∃ T Q : ℂ → ℂ, Differentiable ℂ T ∧ Differentiable ℂ Q ∧
      (k n : ℕ∞) ≤ analyticOrderAt (fun z => Fd n z * T z - ψ (w n) z) (w n) ∧
      (∀ z : ℂ, ‖z‖ ≤ ‖w n‖ / 2 → z ≠ w n →
        ‖T z / (z - w n) ^ (k n) - Q z‖ ≤ (1 / 2 : ℝ) ^ n) := by
    intro n
    by_cases hk0 : k n = 0
    · refine ⟨0, 0, differentiable_const 0, differentiable_const 0, ?_, ?_⟩
      · simp [hk0]
      · intro z _ _
        simp only [Pi.zero_apply, zero_div, sub_zero, norm_zero]
        positivity
    · have hFz : F (w n) = 0 := by
        refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
        rw [← hkdef n]
        exact_mod_cast hk0
      have hχa : AnalyticAt ℂ (fun z => ψ (w n) z / Fd n z) (w n) :=
        (hψ _ hFz).div ((hFdd n).analyticAt _) (hFdne n)
      obtain ⟨T, hTd, hTord⟩ := exists_entire_sub_analyticOrderAt_ge hχa (k n)
      have hord : (k n : ℕ∞) ≤ analyticOrderAt (fun z => Fd n z * T z - ψ (w n) z) (w n) := by
        have hev : (fun z => Fd n z * T z - ψ (w n) z) =ᶠ[𝓝 (w n)]
            (-(Fd n)) * ((fun z => ψ (w n) z / Fd n z) - T) := by
          have hne : ∀ᶠ z in 𝓝 (w n), Fd n z ≠ 0 :=
            ((hFdd n).continuous.continuousAt).eventually_ne (hFdne n)
          filter_upwards [hne] with z hz
          have hcancel : ψ (w n) z / Fd n z * Fd n z = ψ (w n) z := by field_simp
          simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
          linear_combination hcancel
        rw [analyticOrderAt_congr hev,
          _root_.analyticOrderAt_mul (((hFdd n).analyticAt _).neg)
            (hχa.sub (hTd.analyticAt _))]
        exact le_add_of_nonneg_of_le zero_le hTord
      by_cases hw0 : w n = 0
      · refine ⟨T, 0, hTd, differentiable_const 0, hord, ?_⟩
        intro z hz hzne
        exfalso
        apply hzne
        rw [hw0] at hz ⊢
        have hz0 : ‖z‖ ≤ 0 := by simpa using hz
        exact norm_le_zero_iff.mp hz0
      · have hr : 0 < ‖w n‖ := norm_pos_iff.mpr hw0
        have hdiffon : DifferentiableOn ℂ (fun z => T z / (z - w n) ^ (k n))
            (ball 0 ‖w n‖) := by
          intro z hz
          have hzne : z ≠ w n := by
            intro h
            rw [h] at hz
            simp [mem_ball, dist_zero_right] at hz
          have hden : ((z - w n) ^ (k n) : ℂ) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzne)
          exact ((hTd z).div (by fun_prop) hden).differentiableWithinAt
        obtain ⟨q, hqd, hq⟩ := exists_entire_approx hr hdiffon (ε := (1 / 2 : ℝ) ^ n)
          (by positivity)
        exact ⟨T, q, hTd, hqd, hord, fun z hz _ => hq z hz⟩
  choose T Q hTd hQd hTord hQapp using hTQ
  -- ### The series.
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℂ → ℂ, ∀ n z, c n z = Fd n z * T n z - F z * Q n z :=
    ⟨_, fun _ _ => rfl⟩
  have hcd : ∀ n, Differentiable ℂ (c n) := by
    intro n
    have : c n = fun z => Fd n z * T n z - F z * Q n z := funext (hcdef n)
    rw [this]
    exact ((hFdd n).mul (hTd n)).sub (hF.mul (hQd n))
  have hbnd : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖c n z‖ ≤ u n := by
    intro R
    set R' : ℝ := max R 1 with hR'
    have hR'1 : (1 : ℝ) ≤ R' := le_max_right R 1
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
      hF.continuous.continuousOn
    have hM0 : (0 : ℝ) ≤ max M 0 := le_max_right M 0
    refine ⟨fun n => max M 0 * (1 / 2 : ℝ) ^ n, ?_, fun n => by positivity, ?_⟩
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [hwtend.eventually_ge_atTop (2 * R')] with n hn z hz
      have hzR' : ‖z‖ ≤ R' := hz.trans (le_max_left R 1)
      have hzne : z ≠ w n := by
        intro h
        rw [h] at hzR'
        linarith
      have hpow : (z - w n) ^ (k n) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzne)
      have hceq : c n z = F z * (T n z / (z - w n) ^ (k n) - Q n z) := by
        rw [hcdef n z, hFde n z]
        field_simp
      rw [hceq, norm_mul]
      refine mul_le_mul ?_ (hQapp n z (by linarith) hzne) (norm_nonneg _) hM0
      exact (hM z (by simpa [mem_closedBall, dist_zero_right] using hzR')).trans (le_max_left M 0)
  have hbnd' : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R → ‖c n z‖ ≤ u n := by
    intro R
    obtain ⟨u, h1, -, h3⟩ := hbnd R
    exact ⟨u, h1, h3⟩
  refine ⟨fun z => ∑' n, c n z, differentiable_tsum_of_eventually_norm_le hcd hbnd', ?_⟩
  intro ζ
  by_cases hζ : F ζ = 0
  · obtain ⟨m, rfl⟩ := hzero_mem ζ hζ
    rw [← hkdef m]
    -- The interpolation error splits into three pieces, each of order `≥ k m` at `w m`.
    have hsplit : (fun z => (∑' n, c n z) - ψ (w m) z) =
        (fun z => Fd m z * T m z - ψ (w m) z)
          + ((fun z => (∑' n, c n z) - c m z) - fun z => F z * Q m z) := by
      funext z
      simp only [Pi.add_apply, Pi.sub_apply, hcdef m z]
      ring
    rw [hsplit]
    refine le_trans ?_ le_analyticOrderAt_add
    refine le_min (hTord m) ?_
    refine le_trans ?_ le_analyticOrderAt_sub
    refine le_min ?_ ?_
    · refine natCast_le_analyticOrderAt_tsum_sub hcd hbnd ?_
      intro n hnm
      have hne : w m ≠ w n := fun h => hnm (hwinj h.symm)
      have hceq : c n = (fun z => Fd n z * T n z) - fun z => F z * Q n z :=
        funext fun z => hcdef n z
      rw [hceq]
      refine le_trans ?_ le_analyticOrderAt_sub
      refine le_min ?_ ?_
      · rw [show (fun z => Fd n z * T n z) = Fd n * T n from rfl,
          R_37.analyticOrderAt_mul (hFdd n) (hTd n) (w m), hFdord n (w m) hne, ← hkdef m]
        exact le_self_add
      · rw [show (fun z => F z * Q n z) = F * Q n from rfl,
          R_37.analyticOrderAt_mul hF (hQd n) (w m), ← hkdef m]
        exact le_self_add
    · rw [show (fun z => F z * Q m z) = F * Q m from rfl,
        R_37.analyticOrderAt_mul hF (hQd m) (w m), ← hkdef m]
      exact le_self_add
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr hζ)]
    exact zero_le

/-- **Wedderburn's lemma, analytic half.**  If `F ≠ 0` and `G` are entire with no common zero,
then there is an entire `b` which is an *inverse of `G` modulo `F`*: the entire function
`1 - G * b` vanishes at every point at least to the order of `F`, i.e. `F ∣ 1 - G * b` in the
ring of entire functions.

This is the case `ψ ζ = G⁻¹` of `DartLean.R_37.exists_entire_interp`. -/
theorem exists_entire_inv_mod {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : ∃ z, F z ≠ 0)
    (hG : Differentiable ℂ G) (hcop : ∀ z, F z = 0 → G z ≠ 0) :
    ∃ b : ℂ → ℂ, Differentiable ℂ b ∧
      ∀ ζ, analyticOrderAt F ζ ≤ analyticOrderAt (fun z => 1 - G z * b z) ζ := by
  obtain ⟨b, hbd, hb⟩ := exists_entire_interp hF hF0 (fun _ z => (G z)⁻¹)
    fun ζ hζ => ((hG.analyticAt ζ).inv (hcop ζ hζ))
  refine ⟨b, hbd, fun ζ => ?_⟩
  by_cases hζ : F ζ = 0
  · have hGζ : G ζ ≠ 0 := hcop ζ hζ
    have hev : (fun z => 1 - G z * b z) =ᶠ[𝓝 ζ] (-G) * (b - G⁻¹) := by
      have hne : ∀ᶠ z in 𝓝 ζ, G z ≠ 0 := (hG.continuous.continuousAt).eventually_ne hGζ
      filter_upwards [hne] with z hz
      have hcancel : G z * (G z)⁻¹ = 1 := mul_inv_cancel₀ hz
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.inv_apply]
      linear_combination -hcancel
    rw [analyticOrderAt_congr hev,
      _root_.analyticOrderAt_mul ((hG.analyticAt ζ).neg)
        ((hbd.analyticAt ζ).sub ((hG.analyticAt ζ).inv hGζ))]
    exact le_add_of_nonneg_of_le zero_le (hb ζ)
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr hζ)]
    exact zero_le

end R_37

end DartLean
