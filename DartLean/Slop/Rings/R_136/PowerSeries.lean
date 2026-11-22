module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Convergent power series in `k` complex variables, and the bridge to analytic germs

Mathlib's analyticity (`AnalyticAt`, via `FormalMultilinearSeries`) has no monomial coefficients,
while the Weierstrass division algorithm (in `Division.lean`) is a statement about coefficients.
This file connects the two, for power series `a : MvPowerSeries (Fin k) ℂ` measured by the
weighted `ℓ¹` norms

  `wnorm ρ a = ∑' ν, ‖a_ν‖ ρ^ν ∈ [0, ∞]`   (`ρ : Fin k → ℝ≥0` a polyradius).

* `ev a z = ∑' ν, a_ν z^ν`; it is additive and multiplicative (`ev_add`, `ev_mul`, the Cauchy
  product) on the polydisc of any polyradius with `wnorm ρ a < ∞`.
* `analyticAt_ev` (**convergent series ⇒ analytic**): if `wnorm (fun _ ↦ s) a < ∞` with `s > 0`,
  `ev a` is analytic at `0`; the explicit `FormalMultilinearSeries` sends `m` to
  `∑_{|ν| = m} a_ν · (v ↦ ∏_j v_j (w_ν j))` for a word `w_ν` listing the variables of `z^ν`.
* `exists_series_of_analyticAt` (**analytic ⇒ convergent series**): if `F` is analytic at `0`, with
  power series `p`, then `a_ν = ∑_{words w of content ν} p_{|ν|}(e_{w_1}, …, e_{w_m})` has
  `wnorm (fun _ ↦ s) a < ∞` for small `s > 0` and `F = ev a` near `0`. -/

open Filter Topology ENNReal NNReal Finset

namespace DartLean

namespace R_136

variable {k : ℕ}

/-- Total degree of a multi-index. -/
def deg (ν : Fin k →₀ ℕ) : ℕ := ∑ i, ν i

/-- The monomial `z^ν`. -/
def mon (ν : Fin k →₀ ℕ) (z : Fin k → ℂ) : ℂ := ∏ i, z i ^ ν i

/-- The weight `ρ^ν` of a polyradius. -/
def wt (ρ : Fin k → ℝ≥0) (ν : Fin k →₀ ℕ) : ℝ≥0 := ∏ i, ρ i ^ ν i

/-- The weighted `ℓ¹` norm `∑ ‖a_ν‖ ρ^ν` of a power series (possibly infinite). -/
noncomputable def wnorm (ρ : Fin k → ℝ≥0) (a : MvPowerSeries (Fin k) ℂ) : ℝ≥0∞ :=
  ∑' ν, ‖MvPowerSeries.coeff ν a‖ₑ * (wt ρ ν : ℝ≥0∞)

/-- The value `∑ a_ν z^ν` of a power series at a point. -/
noncomputable def ev (a : MvPowerSeries (Fin k) ℂ) (z : Fin k → ℂ) : ℂ :=
  ∑' ν, MvPowerSeries.coeff ν a * mon ν z

theorem mon_add (ν μ : Fin k →₀ ℕ) (z : Fin k → ℂ) : mon (ν + μ) z = mon ν z * mon μ z := by
  simp [mon, pow_add, prod_mul_distrib]

@[simp] theorem mon_zero (z : Fin k → ℂ) : mon 0 z = 1 := by simp [mon]

theorem mon_single_one (i : Fin k) (z : Fin k → ℂ) : mon (Finsupp.single i 1) z = z i := by
  classical
  simp [mon, Finsupp.single_apply, pow_ite]

theorem mon_sum {ι : Type*} (s : Finset ι) (f : ι → Fin k →₀ ℕ) (z : Fin k → ℂ) :
    mon (∑ i ∈ s, f i) z = ∏ i ∈ s, mon (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, mon_add, ih]

theorem wt_add (ρ : Fin k → ℝ≥0) (ν μ : Fin k →₀ ℕ) : wt ρ (ν + μ) = wt ρ ν * wt ρ μ := by
  simp [wt, pow_add, prod_mul_distrib]

theorem wt_const (s : ℝ≥0) (ν : Fin k →₀ ℕ) : wt (fun _ ↦ s) ν = s ^ deg ν := by
  simp [wt, deg, prod_pow_eq_pow_sum]

theorem wt_mono {ρ ρ' : Fin k → ℝ≥0} (h : ∀ i, ρ i ≤ ρ' i) (ν : Fin k →₀ ℕ) :
    wt ρ ν ≤ wt ρ' ν :=
  prod_le_prod fun i _ ↦ pow_le_pow_left₀ zero_le (h i) _

theorem enorm_mon (ν : Fin k →₀ ℕ) (z : Fin k → ℂ) :
    ‖mon ν z‖ₑ = (wt (fun i ↦ ‖z i‖₊) ν : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm, mon, nnNorm_prod]
  simp [wt]

theorem wnorm_mono {ρ ρ' : Fin k → ℝ≥0} (h : ∀ i, ρ i ≤ ρ' i) (a : MvPowerSeries (Fin k) ℂ) :
    wnorm ρ a ≤ wnorm ρ' a :=
  tsum_le_tsum fun ν ↦ mul_le_mul_right (ENNReal.coe_le_coe.2 (wt_mono h ν)) _

theorem le_wnorm (ρ : Fin k → ℝ≥0) (a : MvPowerSeries (Fin k) ℂ) (ν : Fin k →₀ ℕ) :
    ‖MvPowerSeries.coeff ν a‖ₑ * (wt ρ ν : ℝ≥0∞) ≤ wnorm ρ a :=
  le_tsum (f := fun ν ↦ ‖MvPowerSeries.coeff ν a‖ₑ * (wt ρ ν : ℝ≥0∞)) ν

theorem sum_le_wnorm (ρ : Fin k → ℝ≥0) (a : MvPowerSeries (Fin k) ℂ) (S : Finset (Fin k →₀ ℕ)) :
    ∑ ν ∈ S, ‖MvPowerSeries.coeff ν a‖ₑ * (wt ρ ν : ℝ≥0∞) ≤ wnorm ρ a :=
  sum_le_tsum S

theorem enorm_term_le {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖₊ ≤ ρ i)
    (a : MvPowerSeries (Fin k) ℂ) (ν : Fin k →₀ ℕ) :
    ‖MvPowerSeries.coeff ν a * mon ν z‖ₑ ≤ ‖MvPowerSeries.coeff ν a‖ₑ * (wt ρ ν : ℝ≥0∞) := by
  rw [eNorm_mul, enorm_mon]
  exact mul_le_mul_right (ENNReal.coe_le_coe.2 (wt_mono hz ν)) _

theorem tsum_enorm_term_le {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖₊ ≤ ρ i)
    (a : MvPowerSeries (Fin k) ℂ) :
    ∑' ν, ‖MvPowerSeries.coeff ν a * mon ν z‖ₑ ≤ wnorm ρ a :=
  tsum_le_tsum (enorm_term_le hz a)

theorem summable_term {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} {a : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm ρ a ≠ ∞) (hz : ∀ i, ‖z i‖₊ ≤ ρ i) :
    Summable fun ν ↦ MvPowerSeries.coeff ν a * mon ν z :=
  Summable.of_eNorm (ne_top_of_le_ne_top ha (tsum_enorm_term_le hz a))

theorem ev_add {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} {a b : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm ρ a ≠ ∞) (hb : wnorm ρ b ≠ ∞) (hz : ∀ i, ‖z i‖₊ ≤ ρ i) :
    ev (a + b) z = ev a z + ev b z := by
  simp only [ev, map_add, add_mul]
  exact (summable_term ha hz).tsum_add (summable_term hb hz)

/-- **Cauchy product**: `ev` is multiplicative on a common polydisc of convergence. -/
theorem ev_mul {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} {a b : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm ρ a ≠ ∞) (hb : wnorm ρ b ≠ ∞) (hz : ∀ i, ‖z i‖₊ ≤ ρ i) :
    ev (a * b) z = ev a z * ev b z := by
  classical
  set f := fun ν ↦ MvPowerSeries.coeff ν a * mon ν z
  set g := fun ν ↦ MvPowerSeries.coeff ν b * mon ν z
  have hf : Summable f := summable_term ha hz
  have hg : Summable g := summable_term hb hz
  have hfg : Summable fun x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) ↦ f x.1 * g x.2 := by
    refine Summable.of_eNorm ?_
    simp_rw [eNorm_mul (f _)]
    rw [tsum_prod (f := fun x y ↦ ‖f x‖ₑ * ‖g y‖ₑ)]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ha (tsum_enorm_term_le hz a))
      (ne_top_of_le_ne_top hb (tsum_enorm_term_le hz b))
  unfold ev
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
  refine tsum_congr fun ν ↦ ?_
  rw [MvPowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx
  simp only [f, g]
  rw [← hx, mon_add]
  ring

/-! ### Convergent series are analytic -/

/-- The variables of `z^ν`, listed with multiplicity. -/
noncomputable def varList (ν : Fin k →₀ ℕ) : List (Fin k) := (Finsupp.toMultiset ν).toList

theorem varList_length (ν : Fin k →₀ ℕ) : (varList ν).length = deg ν := by
  simp [varList, Finsupp.card_toMultiset, Finsupp.sum_fintype, deg]

theorem prod_varList (ν : Fin k →₀ ℕ) (z : Fin k → ℂ) : ((varList ν).map z).prod = mon ν z := by
  rw [varList, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- The multilinear map `v ↦ ∏_j v_j (w_ν j)` on `m = |ν|` arguments whose diagonal is `z^ν`
(and `0` when `m ≠ |ν|`). -/
noncomputable def monML (ν : Fin k →₀ ℕ) (m : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ Fin k → ℂ) ℂ :=
  if h : (varList ν).length = m then
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
      fun j ↦ ContinuousLinearMap.proj ((varList ν).get (Fin.cast h.symm j))
  else 0

theorem monML_const {ν : Fin k →₀ ℕ} {m : ℕ} (h : deg ν = m) (z : Fin k → ℂ) :
    monML ν m (fun _ ↦ z) = mon ν z := by
  have h' : (varList ν).length = m := (varList_length ν).trans h
  subst h
  rw [monML, dite_eq_left_of_eq_true (eq_true h'), ← prod_varList, ← Fin.prod_univ_fun_getElem (varList ν) z]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
  exact Fintype.prod_equiv (finCongr h'.symm)
    (fun i ↦ z ((varList ν).get (Fin.cast h'.symm i))) (fun i ↦ z (varList ν)[(i : ℕ)])
    fun j ↦ rfl

theorem norm_monML_le (ν : Fin k →₀ ℕ) (m : ℕ) : ‖monML ν m‖ ≤ 1 := by
  rw [monML]
  split_ifs with h
  · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply, norm_prod,
      one_mul]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_pi_norm (v j) _
  · simp

/-- Multi-indices of total degree `m`. -/
noncomputable def degFinset (k m : ℕ) : Finset (Fin k →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ m

theorem mem_degFinset {m : ℕ} {ν : Fin k →₀ ℕ} : ν ∈ degFinset k m ↔ deg ν = m := by
  simp [degFinset, Finset.mem_finsuppAntidiag, deg]

/-- The formal multilinear series of a power series. -/
noncomputable def mlSeries (a : MvPowerSeries (Fin k) ℂ) :
    FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ :=
  fun m ↦ ∑ ν ∈ degFinset k m, MvPowerSeries.coeff ν a • monML ν m

theorem mlSeries_const (a : MvPowerSeries (Fin k) ℂ) (m : ℕ) (z : Fin k → ℂ) :
    mlSeries a m (fun _ ↦ z) = ∑ ν ∈ degFinset k m, MvPowerSeries.coeff ν a * mon ν z := by
  simp only [mlSeries, _root_.sum_apply, smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun ν hν ↦ by rw [monML_const (mem_degFinset.1 hν)]

theorem nnnorm_mlSeries_mul_le (a : MvPowerSeries (Fin k) ℂ) (m : ℕ) (s : ℝ≥0) :
    ‖mlSeries a m‖₊ * s ^ m ≤
      ∑ ν ∈ degFinset k m, ‖MvPowerSeries.coeff ν a‖₊ * wt (fun _ ↦ s) ν := by
  calc ‖mlSeries a m‖₊ * s ^ m
      ≤ (∑ ν ∈ degFinset k m, ‖MvPowerSeries.coeff ν a • monML ν m‖₊) * s ^ m :=
        mul_le_mul_left (nnNorm_sum_le _ _) _
    _ ≤ (∑ ν ∈ degFinset k m, ‖MvPowerSeries.coeff ν a‖₊) * s ^ m := by
        refine mul_le_mul_left (sum_le_sum fun ν _ ↦ ?_) _
        rw [nnNorm_smul]
        exact mul_le_of_le_one_right zero_le (norm_monML_le ν m)
    _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun ν hν ↦ by rw [wt_const, mem_degFinset.1 hν]

theorem nnnorm_le_of_mem_eball {s : ℝ≥0} {y : Fin k → ℂ} (hy : y ∈ Metric.eball (0 : Fin k → ℂ) s)
    (i : Fin k) : ‖y i‖₊ ≤ s := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
  exact (nnNorm_le_pi_nnNorm y i).trans hy.le

/-- **A convergent power series is analytic**: explicit power series on the polydisc. -/
theorem hasFPowerSeriesOnBall_ev {s : ℝ≥0} (hs : 0 < s) {a : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm (fun _ ↦ s) a ≠ ∞) : HasFPowerSeriesOnBall (ev a) (mlSeries a) 0 s where
  r_le := by
    refine (mlSeries a).le_radius_of_bound_nnreal (wnorm (fun _ ↦ s) a).toNNReal fun m ↦ ?_
    refine (nnnorm_mlSeries_mul_le a m s).trans ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ha]
    push_cast
    exact sum_le_wnorm _ a _
  r_pos := by exact_mod_cast hs
  hasSum := by
    intro y hy
    rw [zero_add]
    have hsum := HasSum.tsum_fiberwise (summable_term ha (nnnorm_le_of_mem_eball hy)).hasSum
      (deg : (Fin k →₀ ℕ) → ℕ)
    convert hsum using 1
    · funext m
      rw [mlSeries_const, ← Finset.tsum_subtype]
      refine tsum_congr_set_coe (fun ν ↦ MvPowerSeries.coeff ν a * mon ν y) (Set.ext fun ν ↦ ?_)
      rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_degFinset]
    · rfl

theorem analyticAt_ev {s : ℝ≥0} (hs : 0 < s) {a : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm (fun _ ↦ s) a ≠ ∞) : AnalyticAt ℂ (ev a) 0 :=
  (hasFPowerSeriesOnBall_ev hs ha).analyticAt

/-! ### Analytic functions are convergent series -/

/-- Words in the variables: `x = ⟨m, w⟩` with `w : Fin m → Fin k`. -/
abbrev Word (k : ℕ) := Σ m : ℕ, (Fin m → Fin k)

/-- The multi-index (content) of a word. -/
noncomputable def content (x : Word k) : Fin k →₀ ℕ := ∑ j, Finsupp.single (x.2 j) 1

theorem deg_content (x : Word k) : deg (content x) = x.1 := by
  classical
  simp only [deg, content, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

theorem mon_content (x : Word k) (y : Fin k → ℂ) : mon (content x) y = ∏ j, y (x.2 j) := by
  rw [content, mon_sum]
  simp [mon_single_one]

/-- The value of the `m`-th term of a multilinear series on the basis vectors named by a word. -/
noncomputable def wordCoeff (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) (x : Word k) : ℂ :=
  p x.1 (fun j ↦ Pi.single (x.2 j) 1)

theorem nnnorm_wordCoeff_le (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) (x : Word k) :
    ‖wordCoeff p x‖₊ ≤ ‖p x.1‖₊ := by
  classical
  refine ((p x.1).le_opNNNorm _).trans ?_
  simp [Pi.nnNorm_single]

/-- The power series whose `ν`-coefficient collects the words of content `ν`. -/
noncomputable def seriesOf (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) :
    MvPowerSeries (Fin k) ℂ :=
  fun ν ↦ ∑' x : content ⁻¹' {ν}, wordCoeff p x

theorem apply_diag_eq_sum_words (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) (m : ℕ)
    (y : Fin k → ℂ) :
    p m (fun _ ↦ y) = ∑ w : Fin m → Fin k, wordCoeff p ⟨m, w⟩ * ∏ j, y (w j) := by
  classical
  have : (fun _ : Fin m ↦ y) = fun _ ↦ ∑ i, y i • Pi.single i (1 : ℂ) :=
    funext fun _ ↦ pi_eq_sum_univ' y
  rw [this, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ (p m) (fun j ↦ y (w j))
    (fun j ↦ Pi.single (w j) 1), smul_eq_mul, mul_comm]
  rfl

theorem tsum_word_bound (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) (t : ℝ≥0)
    (ht : (((k : ℝ≥0) * t : ℝ≥0) : ℝ≥0∞) < p.radius) :
    ∑' x : Word k, (‖p x.1‖₊ : ℝ≥0∞) * (t : ℝ≥0∞) ^ x.1 ≠ ∞ := by
  rw [tsum_sigma']
  have : ∀ m, ∑' w : (Fin m → Fin k), (‖p m‖₊ : ℝ≥0∞) * (t : ℝ≥0∞) ^ m =
      ((‖p m‖₊ * ((k : ℝ≥0) * t) ^ m : ℝ≥0) : ℝ≥0∞) := by
    intro m
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp_rw [this]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (p.summable_nnNorm_mul_pow ht)

/-- **An analytic function is a convergent power series near the origin.** -/
theorem exists_series_of_analyticAt {F : (Fin k → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ (a : MvPowerSeries (Fin k) ℂ) (s : ℝ≥0), 0 < s ∧ wnorm (fun _ ↦ s) a ≠ ∞ ∧
      ∀ᶠ z in 𝓝 0, F z = ev a z := by
  classical
  obtain ⟨p, r, hp⟩ := hF
  obtain ⟨r0, hr0, hr0r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr0' : 0 < r0 := by exact_mod_cast hr0
  set s : ℝ≥0 := r0 / (k + 1) with hs_def
  have hk1 : (0 : ℝ≥0) < k + 1 := by positivity
  have hs : 0 < s := div_pos hr0' hk1
  have hsk : ((k : ℝ≥0) + 1) * s = r0 := by
    rw [hs_def, mul_div_cancel₀ _ hk1.ne']
  have hks : (k : ℝ≥0) * s < r0 := by
    rw [← hsk]
    exact (mul_lt_mul_iff_left₀ hs).2 (lt_add_one _)
  have hsr0 : s ≤ r0 := by
    rw [← hsk]
    exact le_mul_of_one_le_left zero_le (by simp)
  have hrad : ∀ t : ℝ≥0, t ≤ s → (((k : ℝ≥0) * t : ℝ≥0) : ℝ≥0∞) < p.radius := by
    intro t ht
    refine lt_of_lt_of_le ?_ (hr0r.le.trans hp.r_le)
    exact_mod_cast (mul_le_mul_right ht _).trans_lt hks
  refine ⟨seriesOf p, s, hs, ?_, ?_⟩
  · refine ne_top_of_le_ne_top (tsum_word_bound p s (hrad s le_rfl)) ?_
    calc wnorm (fun _ ↦ s) (seriesOf p)
        = ∑' ν, ‖∑' x : (content (k := k)) ⁻¹' {ν}, wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ deg ν := by
          simp only [wnorm, wt_const, ENNReal.coe_pow]
          rfl
      _ ≤ ∑' ν, ∑' x : (content (k := k)) ⁻¹' {ν}, ‖wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ (x : Word k).1 := by
          refine tsum_le_tsum fun ν ↦ ?_
          calc ‖∑' x : (content (k := k)) ⁻¹' {ν}, wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ deg ν
              ≤ (∑' x : (content (k := k)) ⁻¹' {ν}, ‖wordCoeff p x‖ₑ) * (s : ℝ≥0∞) ^ deg ν :=
                mul_le_mul_left eNorm_tsum_le_tsum_eNorm _
            _ = ∑' x : (content (k := k)) ⁻¹' {ν}, ‖wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ deg ν :=
                ENNReal.tsum_mul_right.symm
            _ = _ := tsum_congr fun x ↦ by
                rw [← deg_content (x : Word k), show content (x : Word k) = ν from x.property]
      _ = ∑' x : Word k, ‖wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ x.1 :=
          tsum_fiberwise (fun x : Word k ↦ ‖wordCoeff p x‖ₑ * (s : ℝ≥0∞) ^ x.1) content
      _ ≤ ∑' x : Word k, (‖p x.1‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ x.1 :=
          tsum_le_tsum fun x ↦ by
            gcongr
            rw [eNorm_eq_nnNorm]; exact ENNReal.coe_le_coe.mpr (nnnorm_wordCoeff_le p x)
  · filter_upwards [Metric.eball_mem_nhds (0 : Fin k → ℂ)
      (show (0 : ℝ≥0∞) < s by exact_mod_cast hs)] with y hy
    have hy' := hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy'
    have hyr : y ∈ Metric.eball (0 : Fin k → ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact lt_of_lt_of_le (by exact_mod_cast hy'.trans_le hsr0) hr0r.le
    set T : Word k → ℂ := fun x ↦ wordCoeff p x * mon (content x) y with hT_def
    have hT : Summable T := by
      refine Summable.of_eNorm (ne_top_of_le_ne_top (tsum_word_bound p ‖y‖₊ (hrad _ hy'.le))
        (tsum_le_tsum fun x ↦ ?_))
      rw [hT_def, eNorm_mul, mon_content, eNorm_eq_nnNorm, eNorm_eq_nnNorm, nnNorm_prod]
      push_cast
      refine mul_le_mul' (by exact_mod_cast nnnorm_wordCoeff_le p x) ?_
      calc ∏ j, ((‖y (x.2 j)‖₊ : ℝ≥0) : ℝ≥0∞) ≤ ∏ _j : Fin x.1, ((‖y‖₊ : ℝ≥0) : ℝ≥0∞) :=
            Finset.prod_le_prod fun j _ ↦ by exact_mod_cast nnNorm_le_pi_nnNorm y _
        _ = _ := by simp
    have h1 : HasSum (fun m ↦ p m (fun _ ↦ y)) (∑' x, T x) := by
      refine hT.hasSum.sigma fun m ↦ ?_
      rw [apply_diag_eq_sum_words]
      convert hasSum_fintype (fun w : Fin m → Fin k ↦ T ⟨m, w⟩) using 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [hT_def, mon_content]
    have h2 := hp.hasSum hyr
    rw [zero_add] at h2
    rw [h2.unique h1, ← (HasSum.tsum_fiberwise hT.hasSum content).tsum_eq]
    refine tsum_congr fun ν ↦ ?_
    rw [show MvPowerSeries.coeff ν (seriesOf p) = ∑' x : (content (k := k)) ⁻¹' {ν}, wordCoeff p x from rfl,
      ← _root_.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    simp only [hT_def]
    rw [show content (x : Word k) = ν from x.property]

end R_136

end DartLean
