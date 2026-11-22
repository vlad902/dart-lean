module

public import DartLean.Slop.Rings.R_130.Def
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import MathlibPRs.PR31999.RingTheory.GlobalDimension

@[expose] public section

/-!
# `R_130 = C([0,1])`: `gl.dim ≥ 3` (ZFC)

Localize at `M = {u | u(t) ≠ 0 for t > 0}`; `gl.dim M⁻¹R ≤ gl.dim R`
(`globalDimension_localization_le`).  In `M⁻¹R` the element `f(t) = t sin²(π/t)` is a
non-zero-divisor (it vanishes only on the countable set `{0} ∪ {1/n}`), and for `T ⊆ ℕ` the
fractions `t φ_T(1/t) / t` form a Boolean family of idempotents modulo `f`, where `φ_T` is a
continuous plateau function equal to `1` within `1/4` of the integers `m` with
`(Nat.unpair m).1 ∈ T` and to `0` within `1/4` of the other integers.  A function `D` vanishing
on all plateaus is divisible by `f` after multiplying by `t` (`mem_span_of_plateau`): off the
plateaus `sin²(π/t) ≥ 1/2`, so `D t / f` is continuous, also at `0`.  Then
`three_le_globalDimension_of_quotient` (Osofsky's Theorem A at `ℵ₁` plus Kaplansky's first change
of rings) gives `gl.dim R_130 ≥ 3`.  The value `n + 2 ≤ gl.dim ≤ n + 3` (`2^ℵ₀ = ℵₙ`) depends on
the continuum.
-/

open unitInterval Filter Topology
open scoped Real

namespace DartLean

namespace R_130

/-- `C([0,1])`. -/
abbrev A := C(unitInterval, ℝ)

/-- The coordinate `t`. -/
def tt : A := ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩

/-- Functions nonvanishing on `(0, 1]`. -/
def M : Submonoid A where
  carrier := {u | ∀ t : unitInterval, (t : ℝ) ≠ 0 → u t ≠ 0}
  mul_mem' := fun ha hb t ht ↦ mul_ne_zero (ha t ht) (hb t ht)
  one_mem' := fun _ _ ↦ one_ne_zero

@[simp] theorem tt_apply (t : unitInterval) : tt t = t := rfl

theorem tt_mem : tt ∈ M := fun _ ht ↦ ht

/-- `t ↦ t · h(1/t)` is continuous on `[0,1]` for continuous bounded `h`. -/
theorem continuous_mul_inv {h : ℝ → ℝ} (hc : Continuous h) (hb : ∀ s, |h s| ≤ 1) :
    Continuous fun t : unitInterval ↦ (t : ℝ) * h (t : ℝ)⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  by_cases h0 : (t₀ : ℝ) = 0
  · have hval : (t₀ : ℝ) * h (t₀ : ℝ)⁻¹ = 0 := by rw [h0, zero_mul]
    rw [ContinuousAt, hval]
    refine squeeze_zero_norm (fun t ↦ ?_) (?_ : Tendsto (fun t : unitInterval ↦ ‖(t : ℝ)‖) _ _)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
    · have := (continuous_subtypeVal.norm.tendsto t₀ : Tendsto (fun t : unitInterval ↦
        ‖(t : ℝ)‖) _ _)
      rwa [h0, norm_zero] at this
  · exact continuous_subtypeVal.continuousAt.mul
      (hc.continuousAt.comp (continuous_subtypeVal.continuousAt.inv₀ h0))

/-! ### `f(t) = t sin²(π/t)` -/

/-- `f(t) = t sin²(π/t)`. -/
noncomputable def fz : A :=
  ⟨fun t ↦ (t : ℝ) * Real.sin (π * (t : ℝ)⁻¹) ^ 2,
    continuous_mul_inv (h := fun s ↦ Real.sin (π * s) ^ 2) (by fun_prop) fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _⟩

theorem fz_apply (t : unitInterval) : fz t = (t : ℝ) * Real.sin (π * (t : ℝ)⁻¹) ^ 2 := rfl

/-- The zeros of `f` other than `0` are the `1/n`. -/
theorem eq_int_of_fz_eq_zero {t : unitInterval} (ht : (t : ℝ) ≠ 0) (h : fz t = 0) :
    ∃ n : ℤ, (t : ℝ)⁻¹ = n := by
  rw [fz_apply, mul_eq_zero] at h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (pow_eq_zero_iff two_ne_zero |>.mp (h.resolve_left ht))
  exact ⟨n, mul_left_cancel₀ Real.pi_ne_zero (by rw [← hn]; ring)⟩

/-- Off the plateaus, `sin²(π s) ≥ 1/2`. -/
theorem sin_sq_ge (s : ℝ) (h : ∀ n : ℤ, 1 / 4 < |s - n|) : 1 / 2 ≤ Real.sin (π * s) ^ 2 := by
  set r := s - round s
  have hr : |r| ≤ 1 / 2 := abs_sub_round s
  have hr' : 1 / 4 < |r| := h (round s)
  have hsr : Real.sin (π * s) ^ 2 = Real.sin (π * |r|) ^ 2 := by
    have : π * s = π * r + (round s : ℤ) * π := by simp only [r]; ring
    have h1 : ((-1 : ℝ) ^ round s) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      exact Even.neg_one_zpow ⟨round s, by push_cast; ring⟩
    rw [this, Real.sin_add_int_mul_pi, mul_pow, h1, one_mul]
    rcases abs_cases r with ⟨hab, -⟩ | ⟨hab, -⟩
    · rw [hab]
    · rw [hab, mul_neg, Real.sin_neg, neg_sq]
  rw [hsr]
  have h1 : Real.sin (π / 4) ≤ Real.sin (π * |r|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_pi_div_four] at h1
  have h2 : 0 ≤ √2 / 2 := by positivity
  have h3 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

/-! ### Divisibility by `f` of functions vanishing on the plateaus -/

/-- `t` lies on a plateau: `1/t` within `1/4` of an integer. -/
def OnPlateau (t : unitInterval) : Prop := ∃ n : ℤ, |(t : ℝ)⁻¹ - n| ≤ 1 / 4

/-- **Divisibility.**  A `D` vanishing at `0` and on all plateaus satisfies `D / s ∈ (f)` in
`M⁻¹ A`: `t D = f c` with `c = t D / f` continuous. -/
theorem mem_span_of_plateau (D : A) (hD0 : ∀ t : unitInterval, (t : ℝ) = 0 → D t = 0)
    (hD : ∀ t : unitInterval, (t : ℝ) ≠ 0 → OnPlateau t → D t = 0) (s : M) :
    Localization.mk D s ∈ Ideal.span {algebraMap A (Localization M) fz} := by
  classical
  let cf : unitInterval → ℝ := fun t ↦ if fz t = 0 then 0 else D t * t / fz t
  have hDz : ∀ t, D t ≠ 0 → (t : ℝ) ≠ 0 ∧ ∀ n : ℤ, 1 / 4 < |(t : ℝ)⁻¹ - n| := fun t hDt ↦ by
    have ht : (t : ℝ) ≠ 0 := fun h0 ↦ hDt (hD0 t h0)
    exact ⟨ht, fun n ↦ not_le.mp fun hn ↦ hDt (hD t ht ⟨n, hn⟩)⟩
  have hbound : ∀ t, ‖cf t‖ ≤ 2 * ‖D t‖ := by
    intro t
    by_cases hf : fz t = 0
    · simp [cf, hf]
    by_cases hDt : D t = 0
    · simp [cf, hf, hDt]
    obtain ⟨ht, hn⟩ := hDz t hDt
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hsin := sin_sq_ge _ hn
    have hfge : (t : ℝ) / 2 ≤ fz t := by rw [fz_apply]; nlinarith
    have hfpos : 0 < fz t := by linarith
    simp only [cf, hf, ite_false]
    rw [norm_div, norm_mul, Real.norm_of_nonneg htpos.le, Real.norm_of_nonneg hfpos.le,
      div_le_iff₀ hfpos]
    nlinarith [norm_nonneg (D t)]
  have hcont : Continuous cf := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    by_cases h0 : (t₀ : ℝ) = 0
    · have hc0 : cf t₀ = 0 := by
        have : fz t₀ = 0 := by rw [fz_apply, h0, zero_mul]
        simp [cf, this]
      rw [ContinuousAt, hc0]
      refine squeeze_zero_norm hbound ?_
      have := ((D.continuous.norm.const_mul 2).tendsto t₀ : Tendsto (fun t ↦ 2 * ‖D t‖) _ _)
      rwa [hD0 t₀ h0, norm_zero, mul_zero] at this
    · by_cases hp : ∃ n : ℤ, |(t₀ : ℝ)⁻¹ - n| < 1 / 4
      · obtain ⟨n, hn⟩ := hp
        have hev : ∀ᶠ t : unitInterval in 𝓝 t₀, (t : ℝ) ≠ 0 ∧ |(t : ℝ)⁻¹ - n| < 1 / 4 := by
          refine (continuous_subtypeVal.continuousAt.eventually_ne h0).and ?_
          have hinv : ContinuousAt (fun t : unitInterval ↦ |(t : ℝ)⁻¹ - n|) t₀ :=
            ((continuous_subtypeVal.continuousAt.inv₀ h0).sub
              (continuousAt_const (y := (n : ℝ)))).abs
          exact hinv.eventually (gt_mem_nhds hn)
        have hzero : cf =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
          filter_upwards [hev] with t ht
          simp [cf, hD t ht.1 ⟨n, ht.2.le⟩]
        exact (continuousAt_const.congr hzero.symm)
      · push Not at hp
        have hf0 : fz t₀ ≠ 0 := fun hf ↦ by
          obtain ⟨n, hn⟩ := eq_int_of_fz_eq_zero h0 hf
          have := hp n
          rw [hn, sub_self, abs_zero] at this
          norm_num at this
        have hev : cf =ᶠ[𝓝 t₀] fun t ↦ D t * t / fz t := by
          filter_upwards [fz.continuous.continuousAt.eventually_ne hf0] with t ht
          simp [cf, ht]
        exact ((D.continuous.continuousAt.mul continuous_subtypeVal.continuousAt).div
          fz.continuous.continuousAt hf0).congr hev.symm
  let c : A := ⟨cf, hcont⟩
  have hid : tt * D = fz * c := by
    ext t
    change (t : ℝ) * D t = fz t * cf t
    by_cases hf : fz t = 0
    · simp only [cf, hf, ite_true, mul_zero]
      by_cases ht : (t : ℝ) = 0
      · rw [ht, zero_mul]
      · obtain ⟨n, hn⟩ := eq_int_of_fz_eq_zero ht hf
        rw [hD t ht ⟨n, by rw [hn, sub_self, abs_zero]; norm_num⟩, mul_zero]
    · simp only [cf, hf, ite_false]
      field_simp
  rw [Ideal.mem_span_singleton']
  refine ⟨Localization.mk c (s * ⟨tt, tt_mem⟩), ?_⟩
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, one_mul, mul_one]
  linear_combination (-(s : A)) * hid

/-! ### The plateau functions -/

/-- The integers carrying the value `1` (plus a far-away point keeping the set nonempty). -/
def Lset (T : Set ℕ) : Set ℝ := insert (-10) {r | ∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℝ) = r}

/-- `n ∈ ⋃_{k ∈ T} N_k`, `N_k = {m | (Nat.unpair m).1 = k}`. -/
def InL (T : Set ℕ) (n : ℤ) : Prop := ∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℤ) = n

/-- The plateau function `φ_T`. -/
noncomputable def φ (T : Set ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 (2 - 4 * Metric.infDist s (Lset T)))

theorem φ_continuous (T : Set ℕ) : Continuous (φ T) := by
  unfold φ; fun_prop

theorem abs_φ_le (T : Set ℕ) (s : ℝ) : |φ T s| ≤ 1 := by
  unfold φ
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem φ_plateau (T : Set ℕ) {s : ℝ} (hs : 0 ≤ s) {n : ℤ} (hn : |s - n| ≤ 1 / 4)
    [Decidable (InL T n)] : φ T s = if InL T n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m, hm, rfl⟩ := h
    have hd : Metric.infDist s (Lset T) ≤ 1 / 4 :=
      (Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem (-10)
        (show ((m : ℤ) : ℝ) ∈ {r : ℝ | ∃ m : ℕ, (Nat.unpair m).1 ∈ T ∧ (m : ℝ) = r} from
          ⟨m, hm, by simp⟩))).trans
        (by rw [Real.dist_eq]; exact_mod_cast hn)
    unfold φ
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have hd : 3 / 4 ≤ Metric.infDist s (Lset T) := by
      refine (Metric.le_infDist ⟨-10, Set.mem_insert _ _⟩).mpr fun y hy ↦ ?_
      rw [Real.dist_eq]
      rcases hy with rfl | ⟨m, hm, rfl⟩
      · rw [abs_of_pos (by linarith)]; linarith
      · have hmn : (m : ℤ) ≠ n := fun h' ↦ h ⟨m, hm, h'⟩
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
          have := Int.one_le_abs (sub_ne_zero.mpr hmn)
          exact_mod_cast this
        have := abs_sub_abs_le_abs_sub ((m : ℝ) - n) (s - n)
        rw [show (m : ℝ) - n - (s - n) = -(s - m) by ring, abs_neg] at this
        linarith
    unfold φ
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The numerator `t φ_T(1/t)`. -/
noncomputable def N (T : Set ℕ) : A :=
  ⟨fun t ↦ (t : ℝ) * φ T (t : ℝ)⁻¹, continuous_mul_inv (φ_continuous T) (abs_φ_le T)⟩

theorem N_apply (T : Set ℕ) (t : unitInterval) : N T t = (t : ℝ) * φ T (t : ℝ)⁻¹ := rfl

/-- On a plateau, `φ_T(1/t)` is `χ_T`. -/
theorem φ_on_plateau (T : Set ℕ) {t : unitInterval} {n : ℤ} (hn : |(t : ℝ)⁻¹ - n| ≤ 1 / 4)
    [Decidable (InL T n)] : φ T (t : ℝ)⁻¹ = if InL T n then 1 else 0 :=
  φ_plateau T (inv_nonneg.mpr t.property.1) hn

theorem InL_inter (S T : Set ℕ) (n : ℤ) : InL (S ∩ T) n ↔ InL S n ∧ InL T n := by
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨⟨m, hm.1, h⟩, ⟨m, hm.2, h⟩⟩
  · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', h⟩⟩
    have : m' = m := by exact_mod_cast h
    subst this
    exact ⟨m', ⟨hm, hm'⟩, rfl⟩

/-! ### The Boolean family in `M⁻¹A ⧸ (f)` -/

open FlatChangeOfRings

/-- `f` in `M⁻¹ A`. -/
noncomputable abbrev fL : Localization M := algebraMap A (Localization M) fz

/-- `e T = [t φ_T(1/t) / t]`. -/
noncomputable def e (T : Set ℕ) : Bq fL :=
  Ideal.Quotient.mk _ (Localization.mk (N T) ⟨tt, tt_mem⟩)

theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := by
  classical
  rw [e, e, e, ← map_mul, Ideal.Quotient.eq, Localization.mk_mul,
    show Localization.mk (N (S ∩ T)) (⟨tt, tt_mem⟩ : M) =
      Localization.mk (tt * N (S ∩ T)) (⟨tt, tt_mem⟩ * ⟨tt, tt_mem⟩) by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_mul]; ring⟩,
    Localization.sub_mk]
  refine mem_span_of_plateau _ (fun t ht ↦ ?_) (fun t _ ⟨n, hn⟩ ↦ ?_) _
  · simp only [Submonoid.coe_mul, ContinuousMap.sub_apply, ContinuousMap.mul_apply, tt_apply, ht,
      zero_mul, mul_zero, sub_zero]
  · simp only [Submonoid.coe_mul, ContinuousMap.sub_apply, ContinuousMap.mul_apply, tt_apply,
      N_apply, φ_on_plateau _ hn, InL_inter]
    by_cases hS : InL S n <;> by_cases hT : InL T n <;> simp [hS, hT]

theorem e_empty : e ∅ = 0 := by
  classical
  rw [e, Ideal.Quotient.eq_zero_iff_mem]
  refine mem_span_of_plateau _ (fun t ht ↦ by rw [N_apply, ht, zero_mul])
    (fun t _ ⟨n, hn⟩ ↦ ?_) _
  rw [N_apply, φ_on_plateau _ hn]
  simp [InL]

theorem e_singleton_ne_zero (i : ℕ) : e {i} ≠ 0 := by
  classical
  intro h
  rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  revert ha
  refine Localization.induction_on a fun ⟨c, u⟩ ha ↦ ?_
  change Localization.mk c u * algebraMap A (Localization M) fz = _ at ha
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at ha
  obtain ⟨w, hw⟩ := ha
  set m := Nat.pair i 1
  have hm0 : m ≠ 0 := fun h0 ↦ by
    have := Nat.unpair_pair i 1
    rw [show Nat.pair i 1 = 0 from h0, Nat.unpair_zero] at this
    exact absurd (congrArg Prod.snd this) (by simp)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  let t₀ : unitInterval := ⟨(m : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _), inv_le_one_of_one_le₀ hm1⟩
  have ht₀ : (t₀ : ℝ) ≠ 0 := inv_ne_zero (by positivity)
  have hinv : (t₀ : ℝ)⁻¹ = ((m : ℤ) : ℝ) := by simp [t₀]
  have hfz : fz t₀ = 0 := by
    rw [fz_apply, hinv, mul_comm π, Real.sin_int_mul_pi]; ring
  have hN : N {i} t₀ = t₀ := by
    rw [N_apply, φ_on_plateau _ (n := m) (by rw [hinv, sub_self, abs_zero]; norm_num),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨m, by simp [m], rfl⟩), mul_one]
  have := congrArg (fun F : A ↦ F t₀) hw
  simp only [ContinuousMap.mul_apply, tt_apply, hfz, hN, mul_one, mul_zero] at this
  exact mul_ne_zero (w.property t₀ ht₀) (mul_ne_zero (u.property t₀ ht₀) ht₀) this.symm

theorem fL_mem : fL ∈ nonZeroDivisors (Localization M) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ↦ ?_
  refine Localization.induction_on a fun ⟨c, u⟩ ha ↦ ?_
  change Localization.mk c u * algebraMap A (Localization M) fz = 0 at ha
  change Localization.mk c u = 0
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff] at ha
  obtain ⟨w, hw⟩ := ha
  have hoff : ∀ t : unitInterval, (t : ℝ) ≠ 0 → fz t ≠ 0 → c t = 0 := fun t ht hf ↦ by
    have := congrArg (fun F : A ↦ F t) hw
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at this
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (w.property t ht))).resolve_right hf)
  let Z : Set ℝ := insert 0 (Set.range fun n : ℕ ↦ (n : ℝ)⁻¹)
  have hZd : Dense Zᶜ := ((Set.countable_range _).insert 0).dense_compl ℝ
  set g := Set.IccExtend (zero_le_one' ℝ) (c : unitInterval → ℝ)
  have hg : Continuous g := c.continuous.Icc_extend'
  have hzero : Set.Ioo (0 : ℝ) 1 ∩ Zᶜ ⊆ g ⁻¹' {0} := by
    rintro r ⟨hr, hrZ⟩
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
    change g r = 0
    rw [show g r = c ⟨r, hrI⟩ from Set.IccExtend_val _ _ ⟨r, hrI⟩]
    refine hoff ⟨r, hrI⟩ hr.1.ne' fun hf ↦ hrZ ?_
    obtain ⟨n, hn⟩ := eq_int_of_fz_eq_zero (t := ⟨r, hrI⟩) hr.1.ne' hf
    have hnpos : (0 : ℝ) < n := by rw [← hn]; exact inv_pos.mpr hr.1
    refine Or.inr ⟨n.toNat, ?_⟩
    have : ((n.toNat : ℕ) : ℝ) = n := by
      exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hnpos.le)
    simp only [this, ← hn, inv_inv]
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ g ⁻¹' {0} := by
    rw [← closure_Ioo zero_ne_one]
    have hC : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hg
    exact closure_minimal ((hZd.open_subset_closure_inter isOpen_Ioo).trans
      (closure_minimal hzero hC)) hC
  have hc : c = 0 := by
    ext t
    have := hcl t.property
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    change Set.IccExtend (zero_le_one' ℝ) (c : unitInterval → ℝ) t = 0 at this
    rw [Set.IccExtend_val] at this
    exact this
  rw [hc, Localization.mk_zero]

end R_130

open R_130 in
/-- **`gl.dim C([0,1]) ≥ 3`** (ZFC). -/
theorem three_le_globalDimension_R_130 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} R_130 :=
  (three_le_globalDimension_of_quotient fL_mem e e_inter e_empty e_singleton_ne_zero).trans
    (globalDimension_localization_le M)

end DartLean
