module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_130.EvalIdeal
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_130.UnitIntervalNotUniversallyJapanese
public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Analysis.Real.Cardinality
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Regular.DomainNotField
public import DartLean.Slop.Rings.R_130.Subsets
public import DartLean.Slop.Rings.R_130.ReducedIndependence
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

/-! # `R_130`: ring-property facts

Proofs of `P_m` facts about `R_130` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_130 : P_1 R_130 := by
  dsimp [P_1]
  infer_instance

end

section

open Filter Topology

/-! ### `RING_000130` = `C([0,1], ℝ)` is not co-Hopfian (`PROP_000083`)

DART: *"the function `f(x) = x` is not invertible, but is not a zero divisor since zero divisors
must vanish on a nonempty open interval"*.  `not_P_83_of_regular_nonunit`
(`DartLean/Slop/Regular/DomainNotField.lean`) needs exactly:

* `f` is not a unit — `f 0 = 0`, so `f g = 1` fails at `0`;
* `f` is regular — `g f = 0` gives `g x · x = 0`, hence `g x = 0` for every `x ≠ 0`; and `0` is not
  isolated in `[0,1]`, so continuity along `1/(n+1) → 0` forces `g 0 = 0` too.

The coordinate function is already available as `R_130_coord` from
`DartLean/Slop/Rings/R_130/Subsets.lean`. -/

namespace R_130

/-- The points `1/(n+1) ∈ [0,1]`, a sequence of nonzero points converging to `0`. -/
noncomputable def pt (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      simp⟩

theorem pt_ne_zero (n : ℕ) : (pt n : ℝ) ≠ 0 := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simpa [pt] using this.ne'

theorem tendsto_pt : Filter.Tendsto pt Filter.atTop (𝓝 (⟨0, unitInterval.zero_mem⟩)) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem coord_not_isUnit : ¬ IsUnit (R_130_coord : C(unitInterval, ℝ)) := by
  rintro ⟨u, hu⟩
  have h1 : R_130_coord * (↑u⁻¹ : C(unitInterval, ℝ)) = 1 := by
    rw [← hu]; exact u.mul_inv
  have := congrArg (fun g : C(unitInterval, ℝ) => g ⟨0, unitInterval.zero_mem⟩) h1
  simp [R_130_coord] at this

theorem coord_regular (g : C(unitInterval, ℝ)) (hg : g * R_130_coord = 0) : g = 0 := by
  have hpt : ∀ x : unitInterval, g x * (x : ℝ) = 0 := by
    intro x
    have := congrArg (fun h : C(unitInterval, ℝ) => h x) hg
    simpa [R_130_coord] using this
  have hne : ∀ x : unitInterval, (x : ℝ) ≠ 0 → g x = 0 := fun x hx =>
    (mul_eq_zero.mp (hpt x)).resolve_right hx
  have hzero : g ⟨0, unitInterval.zero_mem⟩ = 0 := by
    have h1 : Filter.Tendsto (fun n => g (pt n)) Filter.atTop
        (𝓝 (g ⟨0, unitInterval.zero_mem⟩)) :=
      (g.continuous.continuousAt).tendsto.comp tendsto_pt
    have h2 : (fun n => g (pt n)) = fun _ => (0 : ℝ) := by
      funext n; exact hne _ (pt_ne_zero n)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  ext x
  rcases eq_or_ne (x : ℝ) 0 with hx | hx
  · have : x = ⟨0, unitInterval.zero_mem⟩ := Subtype.ext hx
    rw [this]
    simpa using hzero
  · simpa using hne x hx

end R_130

/-- **`PROP_000083` ("co-Hopfian") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_83_left_R_130 : ¬ P_83.left R_130 :=
  not_P_83_of_regular_nonunit (R := R_130) (x := R_130_coord)
    R_130.coord_regular R_130.coord_not_isUnit

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` has infinite uniform dimension (`PROP_000085` fails)

DART: *"Choose an infinite set of disjoint, nonempty open intervals, and for each one define an
ideal of functions supported there.  These form an infinite direct sum."*

The ideal-theoretic half of that is `not_P_85_of_isReduced_of_orthogonal`
(`DartLean/Slop/Rings/R_130/ReducedIndependence.lean`): in a **reduced** commutative ring an infinite family of
pairwise orthogonal nonzero elements already forces the principal ideals `(aₙ)` to be independent.
`C([0,1], ℝ)` is reduced (`R_130_nilpotents_eq`), so all that is left is a family of tent functions

  `bumpₙ(x) = max 0 (min (x − 1/(n+2)) (1/(n+1) − x))`,

supported on the pairwise disjoint intervals `(1/(n+2), 1/(n+1))`.  Each is nonzero (positive at
the midpoint) and `bumpₘ · bumpₙ = 0` for `m ≠ n`. -/

namespace R_130

/-- Left endpoint `1/(n+2)` of the `n`-th interval. -/
noncomputable def lo (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

/-- Right endpoint `1/(n+1)` of the `n`-th interval. -/
noncomputable def hi (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem lo_pos (n : ℕ) : 0 < lo n := by unfold lo; positivity

theorem lo_lt_hi (n : ℕ) : lo n < hi n := by
  unfold lo hi
  apply one_div_lt_one_div_of_lt <;> [positivity; linarith]

/-- The intervals are nested to the left: `hi (n+1) = lo n`. -/
theorem hi_succ (n : ℕ) : hi (n + 1) = lo n := by
  unfold lo hi; push_cast; ring_nf

theorem hi_antitone {m n : ℕ} (h : m ≤ n) : hi n ≤ hi m := by
  unfold hi
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right h 1

/-- `hi m ≤ lo n` when `n < m`: the `m`-th interval lies entirely to the left of the `n`-th. -/
theorem hi_le_lo {n m : ℕ} (h : n < m) : hi m ≤ lo n := by
  rw [← hi_succ n]
  exact hi_antitone h

/-- The `n`-th tent function, supported on `[lo n, hi n]`. -/
noncomputable def bump (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun x => max 0 (min ((x : ℝ) - lo n) (hi n - (x : ℝ))),
    continuous_const.max ((continuous_subtypeVal.sub continuous_const).min
      (continuous_const.sub continuous_subtypeVal))⟩

theorem bump_apply (n : ℕ) (x : unitInterval) :
    bump n x = max 0 (min ((x : ℝ) - lo n) (hi n - (x : ℝ))) := rfl

theorem bump_eq_zero_of_le_lo {n : ℕ} {x : unitInterval} (h : (x : ℝ) ≤ lo n) : bump n x = 0 := by
  rw [bump_apply, max_eq_left]
  exact le_trans (min_le_left _ _) (by linarith)

theorem bump_eq_zero_of_hi_le {n : ℕ} {x : unitInterval} (h : hi n ≤ (x : ℝ)) : bump n x = 0 := by
  rw [bump_apply, max_eq_left]
  exact le_trans (min_le_right _ _) (by linarith)

/-- The midpoint of the `n`-th interval, as a point of `[0,1]`. -/
noncomputable def mid (n : ℕ) : unitInterval :=
  ⟨(lo n + hi n) / 2, by
    constructor
    · have := lo_pos n
      have := lo_lt_hi n
      linarith
    · have h1 : hi n ≤ 1 := by
        unfold hi
        rw [div_le_one (by positivity)]
        simp
      have := lo_lt_hi n
      linarith⟩

theorem bump_mid_pos (n : ℕ) : 0 < bump n (mid n) := by
  have hlt := lo_lt_hi n
  rw [bump_apply]
  have hx : ((mid n : unitInterval) : ℝ) = (lo n + hi n) / 2 := rfl
  rw [hx]
  refine lt_max_of_lt_right (lt_min ?_ ?_) <;> linarith

theorem bump_ne_zero (n : ℕ) : bump n ≠ 0 := by
  intro h
  have := congrArg (fun f : C(unitInterval, ℝ) => f (mid n)) h
  simp only [ContinuousMap.zero_apply] at this
  exact absurd this (bump_mid_pos n).ne'

theorem bump_orthogonal {m n : ℕ} (h : m ≠ n) : bump m * bump n = 0 := by
  -- WLOG the two indices are ordered; the higher index has the interval further left
  have key : ∀ i j : ℕ, i < j → ∀ x : unitInterval, bump i x * bump j x = 0 := by
    intro i j hij x
    rcases le_or_gt (x : ℝ) (lo i) with hx | hx
    · rw [bump_eq_zero_of_le_lo hx, zero_mul]
    · rw [bump_eq_zero_of_hi_le (le_of_lt (lt_of_le_of_lt (hi_le_lo hij) hx)), mul_zero]
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact key m n hlt x
  · rw [mul_comm]; exact key n m hlt x

end R_130

/-- **`PROP_000085` ("finite uniform dimension") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_85_left_R_130 : ¬ P_85.left R_130 :=
  not_P_85_of_isReduced_of_orthogonal (R := R_130) R_130.bump R_130.bump_ne_zero
    fun _ _ h => R_130.bump_orthogonal h

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` does not satisfy ACC on principal ideals (`PROP_000088`)

The principal ideals `(x^{1/(k+1)})` form a strictly ascending chain: `x^a = x^b · x^{a-b}` for
`a ≥ b > 0`, while `x^b = x^a · u` with `u` continuous is impossible for `b < a` as `u(x) = x^{b-a}`
is unbounded near `0`. -/

namespace R_130

/-- The function `x ↦ x^a` (`a > 0`) on `[0,1]`. -/
noncomputable def pw (a : ℝ) (ha : 0 < a) : C(unitInterval, ℝ) :=
  ⟨fun x => ((x : ℝ)) ^ a, by fun_prop (disch := exact Or.inr ha.le)⟩

theorem pw_apply (a : ℝ) (ha : 0 < a) (x : unitInterval) : pw a ha x = ((x : ℝ)) ^ a := rfl

theorem pw_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    pw a ha * pw b hb = pw (a + b) (by linarith) := by
  ext x
  simp only [ContinuousMap.mul_apply, pw_apply]
  exact (Real.rpow_add' x.property.1 (by linarith)).symm

theorem pw_dvd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) : pw b hb ∣ pw a ha := by
  rcases hab.eq_or_lt with rfl | h
  · exact dvd_rfl
  · refine ⟨pw (a - b) (by linarith), ?_⟩
    rw [pw_mul]
    simp

theorem not_pw_dvd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a) : ¬ pw a ha ∣ pw b hb := by
  rintro ⟨u, hu⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |u x| ≤ M :=
    ⟨‖u‖, fun x => ContinuousMap.norm_coe_le_norm u x⟩
  set c : ℝ := a - b
  have hc : 0 < c := by simp [c]; linarith
  set t : ℝ := (1 / (|M| + 2)) ^ (1 / c)
  have hpos : 0 < 1 / (|M| + 2) := by positivity
  have ht0 : 0 < t := Real.rpow_pos_of_pos hpos _
  have ht1 : t ≤ 1 := Real.rpow_le_one hpos.le (by
    rw [div_le_one (by positivity)]; linarith [abs_nonneg M]) (by positivity)
  have key := congrArg (fun f : C(unitInterval, ℝ) => f ⟨t, ht0.le, ht1⟩) hu
  simp only [ContinuousMap.mul_apply, pw_apply] at key
  have h1 : t ^ c = 1 / (|M| + 2) := by
    simp only [t]
    rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hc.ne', Real.rpow_one]
  have h2 : t ^ a = t ^ b * t ^ c := by
    rw [← Real.rpow_add ht0]; congr 1; simp [c]
  have hb' : 0 < t ^ b := Real.rpow_pos_of_pos ht0 b
  have h3 : t ^ b = t ^ b * t ^ c * u ⟨t, ht0.le, ht1⟩ := by
    rw [← h2]; exact key
  have h4 : 1 = t ^ c * u ⟨t, ht0.le, ht1⟩ := by
    have := h3
    field_simp at this ⊢
    nlinarith [this]
  have h5 := hM ⟨t, ht0.le, ht1⟩
  rw [h1] at h4
  have hm := abs_nonneg M
  have hu1 : u ⟨t, ht0.le, ht1⟩ ≤ |M| := (le_abs_self _).trans (h5.trans (le_abs_self M))
  have : 1 / (|M| + 2) * u ⟨t, ht0.le, ht1⟩ ≤ 1 / (|M| + 2) * |M| :=
    mul_le_mul_of_nonneg_left hu1 hpos.le
  have h6 : 1 / (|M| + 2) * |M| < 1 := by
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
  linarith

/-- The principal ideal `(x^{1/(k+1)})`. -/
noncomputable def chain (k : ℕ) : {I : Ideal R_130 // I.IsPrincipal} :=
  ⟨Ideal.span {(pw (1 / ((k : ℝ) + 1)) (by positivity) : R_130)}, ⟨_, rfl⟩⟩

end R_130

open R_130 in
/-- `C([0,1], ℝ)` fails ACC on principal ideals (left). -/
@[dart_ring_property]
theorem not_P_88_left_R_130 : ¬ P_88.left R_130 := by
  intro h
  have hmono : Monotone chain := by
    refine monotone_nat_of_le_succ fun k => ?_
    change Ideal.span {(pw (1 / ((k : ℝ) + 1)) _ : R_130)} ≤ Ideal.span {(pw (1 / (((k + 1 : ℕ) : ℝ) + 1)) _ : R_130)}
    rw [Ideal.span_singleton_le_span_singleton]
    refine pw_dvd _ _ ?_
    push_cast
    gcongr
    linarith
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp h) ⟨chain, hmono⟩
  have := congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  change Ideal.span {(pw (1 / ((n : ℝ) + 1)) _ : R_130)} = Ideal.span {(pw (1 / (((n + 1 : ℕ) : ℝ) + 1)) _ : R_130)} at this
  have hle := this.symm.le
  rw [Ideal.span_singleton_le_span_singleton] at hle
  refine not_pw_dvd _ _ ?_ hle
  push_cast
  gcongr
  linarith

/-- `C([0,1], ℝ)` fails ACC on principal ideals (right): it is commutative. -/
@[dart_ring_property]
theorem not_P_88_right_R_130 : ¬ P_88.right R_130 := fun h =>
  not_P_88_left_R_130 (P_88.well_defined (RingEquiv.toOpposite R_130).symm h)

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` is not normal (`PROP_000118`)

At `M = M_{1/2}` the functions `a = (t - 1/2)⁺` and `b = (1/2 - t)⁺` satisfy `a b = 0`, but
neither becomes `0` in `C_M`: `s a = 0` with `s (1/2) ≠ 0` is impossible, since `s ≠ 0` near
`1/2` while `a > 0` just to the right of `1/2` (and symmetrically for `b`).  So `C_M` is not a
domain. -/

open scoped unitInterval

namespace R_130

/-- The point `1/2` of `[0,1]`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A function that does not vanish at `1/2` does not kill a function that is nonzero at points
arbitrarily close to `1/2`. -/
theorem mul_ne_zero_of_near {s a : C(I, ℝ)} (hs : s half ≠ 0)
    (ha : ∀ ε > 0, ∃ t : I, dist t half < ε ∧ a t ≠ 0) : s * a ≠ 0 := by
  intro hsa
  have hev : ∀ᶠ t in nhds half, s t ≠ 0 :=
    s.continuous.continuousAt.eventually_ne hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht, hat⟩ := ha ε hε
  have := congrArg (fun g : C(I, ℝ) => g t) hsa
  simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero] at this
  exact this.elim (hball ht) hat

theorem dist_half (t : I) : dist t half = |(t : ℝ) - 1 / 2| := by
  rw [Subtype.dist_eq, Real.dist_eq]
  rfl

end R_130

/-- **`PROP_000118` ("normal") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_118_R_130 : ¬ P_118 R_130 := by
  rintro ⟨_, h⟩
  have h' : ∀ (p : Ideal C(I, ℝ)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := h
  set M := R_130.evalIdeal R_130.half
  obtain ⟨hdom, -⟩ := h' M
  set a : C(I, ℝ) := ⟨fun t => max 0 ((t : ℝ) - 1 / 2), by fun_prop⟩
  set b : C(I, ℝ) := ⟨fun t => max 0 (1 / 2 - (t : ℝ)), by fun_prop⟩
  have hab : a * b = 0 := by
    ext t
    simp only [a, b, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [max_eq_left (by linarith : (t : ℝ) - 1 / 2 ≤ 0), zero_mul]
    · rw [max_eq_left (by linarith : 1 / 2 - (t : ℝ) ≤ 0), mul_zero]
  have hzero : ∀ c : C(I, ℝ), (∀ ε > 0, ∃ t : I, dist t R_130.half < ε ∧ c t ≠ 0) →
      algebraMap C(I, ℝ) (Localization.AtPrime M) c ≠ 0 := by
    intro c hc h0
    obtain ⟨⟨s, hs⟩, hsc⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl _ c).mp h0
    exact R_130.mul_ne_zero_of_near (s := s) hs hc hsc
  have hmul : algebraMap C(I, ℝ) (Localization.AtPrime M) a *
      algebraMap C(I, ℝ) (Localization.AtPrime M) b = 0 := by
    rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.mp hmul with h0 | h0
  · refine hzero a (fun ε hε => ?_) h0
    set δ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ' : δ ≤ 1 / 4 := min_le_right _ _
    refine ⟨⟨1 / 2 + δ, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [R_130.dist_half]
      simp only [add_sub_cancel_left, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [a, ContinuousMap.coe_mk, add_sub_cancel_left, max_eq_right hδ.le]
      exact hδ.ne'
  · refine hzero b (fun ε hε => ?_) h0
    set δ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ' : δ ≤ 1 / 4 := min_le_right _ _
    refine ⟨⟨1 / 2 - δ, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [R_130.dist_half]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [b, ContinuousMap.coe_mk, sub_sub_cancel, max_eq_right hδ.le]
      exact hδ.ne'

end

section

open scoped unitInterval

/-- The identity function `x ↦ x` on `[0,1]`, as an element of `R_130 = C([0,1], ℝ)`. -/
def R_130.ev : C(I, ℝ) := ⟨fun x => (x : ℝ), continuous_subtypeVal⟩

/-- The ideal of continuous functions vanishing on a *neighbourhood* of `0` (not merely at `0`).
This is the concrete witness that `C([0,1], ℝ)` is not a Jacobson ring. -/
def R_130.vanishNearZero : Ideal C(I, ℝ) where
  carrier := {f | ∃ ε > 0, ∀ x : I, (x : ℝ) < ε → f x = 0}
  zero_mem' := ⟨1, one_pos, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨ε₁, h₁, hf⟩ ⟨ε₂, h₂, hg⟩
    exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun x hx => by
      simp [hf x (lt_of_lt_of_le hx (min_le_left _ _)),
        hg x (lt_of_lt_of_le hx (min_le_right _ _))]⟩
  smul_mem' := by
    rintro c f ⟨ε, hε, hf⟩
    exact ⟨ε, hε, fun x hx => by simp [hf x hx]⟩

/-- `vanishNearZero` is a radical ideal: if `f ^ n` vanishes near `0` then so does `f`. -/
theorem R_130.vanishNearZero_isRadical : R_130.vanishNearZero.IsRadical := by
  intro f hf
  rw [Ideal.mem_radical_iff] at hf
  obtain ⟨n, ε, hε, hn⟩ := hf
  refine ⟨ε, hε, fun x hx => ?_⟩
  have h := hn x hx
  simp only [ContinuousMap.pow_apply] at h
  refine pow_eq_zero_iff ?_ |>.mp h
  rintro rfl
  simp at h

/-- The identity function vanishes at `0` but on no neighbourhood of `0`. -/
theorem R_130.ev_not_mem : R_130.ev ∉ R_130.vanishNearZero := by
  rintro ⟨ε, hε, h⟩
  have ht0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have := h ⟨min (ε / 2) 1, ht0.le, min_le_right _ _⟩
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simp only [R_130.ev, ContinuousMap.coe_mk] at this
  linarith

/-- The identity function *does* lie in the Jacobson radical of `vanishNearZero`: for any `y`,
`1 + y * ev` is `> 1/2` near `0`, so `z := (max (y * ev + 1) (1/2))⁻¹` is a globally continuous
function with `z * (1 + y * ev) = 1` on a neighbourhood of `0`. -/
theorem R_130.ev_mem_jacobson : R_130.ev ∈ R_130.vanishNearZero.jacobson := by
  rw [Ideal.mem_jacobson_iff]
  intro y
  set u : C(I, ℝ) := y * R_130.ev + 1 with hu
  have huval : ∀ x : I, u x = y x * R_130.ev x + 1 := fun x => by rw [hu]; simp
  have hcont : Continuous fun x : I => max (u x) (1 / 2) := u.continuous.max continuous_const
  have hne : ∀ x : I, max (u x) (1 / 2) ≠ 0 :=
    fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  refine ⟨⟨fun x => (max (u x) (1 / 2))⁻¹, hcont.inv₀ hne⟩, ?_⟩
  have hopen : IsOpen {x : I | (1 : ℝ) / 2 < u x} := isOpen_lt continuous_const u.continuous
  have h0 : (0 : I) ∈ {x : I | (1 : ℝ) / 2 < u x} := by
    simp [huval, R_130.ev]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hmem : x ∈ Metric.ball (0 : I) ε := by
    have hd : dist x (0 : I) = |(x : ℝ)| := by simp [Subtype.dist_eq]
    rw [Metric.mem_ball, hd, abs_of_nonneg x.property.1]
    exact hx
  have hgt : (1 : ℝ) / 2 < u x := hball hmem
  have hmax : max (u x) (1 / 2) = u x := max_eq_left hgt.le
  have hux : u x ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.one_apply, ContinuousMap.coe_mk]
  rw [hmax]
  field_simp
  rw [← huval x]
  ring

-- DART records `C([0,1],ℝ)` as *not* a Jacobson ring (`IsJacobsonRing`, "every radical ideal is
-- the intersection of the maximal ideals containing it"). The Jacobson *radical* of `C([0,1],ℝ)`
-- is `{0}` (`R_130_jacobson_eq` in `Def.lean` — the *bottom* radical ideal `⊥` does equal the
-- intersection of all maximals), but being a Jacobson *ring* must hold for *every* radical ideal.
-- The explicit counterexample above is the (radical, non-maximal) ideal `vanishNearZero` of
-- functions vanishing on a whole neighbourhood of `0`: the identity function `ev` lies in its
-- Jacobson radical but not in it, since `1 + y * ev` is invertible near `0` for every `y`.
-- (`vanishNearZero` is the classical `z`-ideal-style example from Gillman–Jerison, *Rings of
-- Continuous Functions*, made concrete enough to avoid needing any of that general theory.)
@[dart_ring_property]
theorem not_P_125_R_130 : ¬ P_125 R_130 := by
  dsimp [P_125, R_130]
  rintro ⟨hcomm, hjac⟩
  have h := (isJacobsonRing_iff.mp hjac) R_130.vanishNearZero R_130.vanishNearZero_isRadical
  exact R_130.ev_not_mem (h ▸ R_130.ev_mem_jacobson)

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` is not catenary (`PROP_000131`)

Some minimal prime `P` lies strictly below the maximal ideal `M_0 = {f | f 0 = 0}`
(`R_130.exists_minimalPrimes_lt_evalIdeal`), and in `C(X, ℝ)` no prime covers a minimal prime
from below another prime (`CXPrime.exists_isPrime_between`, the `exp (-1/f²)` construction), so
there is no finite saturated chain from `P` to `M_0` (`CXPrime.not_isCatenaryOrder_of_lt`). -/

open scoped unitInterval

/-- **`PROP_000131` ("catenary") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_131_R_130 : ¬ P_131 R_130 := by
  rintro ⟨_, hcat⟩
  have hcat' : IsCatenaryOrder (PrimeSpectrum C(I, ℝ)) := hcat
  obtain ⟨P, hP, hlt⟩ := R_130.exists_minimalPrimes_lt_evalIdeal 0
  exact CXPrime.not_isCatenaryOrder_of_lt hP hlt hcat'

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` is not universally Japanese (`PROP_000139`)

The ultrapower argument, set up directly on
`[0,1]` in `DartLean/Slop/Rings/R_130/UnitIntervalNotUniversallyJapanese.lean`: for a suitable ultrafilter `U`
on `ℕ × ℕ` and points `x_{ij} → 0` along columns, the finite-type `C([0,1], ℝ)`-subalgebra
`A = C[z]` of the ultrapower field `ℝ^{ℕ×ℕ}/U` (`z = [wᵢ]`) is a domain whose integral closure in
its fraction field is not a finite `A`-module (`R_130.UnitIntervalUJ.not_isJapanese_A`). -/

/-- **`PROP_000139` ("universally Japanese") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_139_R_130 : ¬ P_139 R_130 := by
  rintro ⟨_, hJ⟩
  have hJ' : ∀ (B : Type) [CommRing B] [Algebra C(unitInterval, ℝ) B],
      Algebra.FiniteType C(unitInterval, ℝ) B → IsDomain B → P138.IsJapanese B := hJ
  exact R_130.UnitIntervalUJ.not_isJapanese_A (hJ' R_130.UnitIntervalUJ.A inferInstance inferInstance)

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` is not J-0 (`PROP_000142`)

Every regular point of `Spec C(X, ℝ)` is a minimal prime
(`CXPrime.mem_minimalPrimes_of_mem_regularLocus`: each prime `Q` satisfies `Q = Q²`, so a
Noetherian `R_Q` has `Q R_Q = 0`).  If `f ≠ 0`, say `f x ≠ 0`, the maximal ideal `M_x` avoids `f`
and is not a minimal prime (`R_130.evalIdeal_notMem_minimalPrimes`), hence is singular: the
singular locus is dense (`not_P_142_of_dense_singular`). -/

open scoped unitInterval

/-- **`PROP_000142` ("J-0") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_142_R_130 : ¬ P_142 R_130 := by
  refine not_P_142_of_dense_singular R_130 fun f hf => ?_
  set g : C(I, ℝ) := f
  obtain ⟨x, hx⟩ : ∃ x : I, g x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (ContinuousMap.ext hc)
  refine ⟨⟨R_130.evalIdeal x, (R_130.evalIdeal_isMaximal x).isPrime⟩, hx, fun hreg => ?_⟩
  exact R_130.evalIdeal_notMem_minimalPrimes x
    (CXPrime.mem_minimalPrimes_of_mem_regularLocus (X := I) _ hreg)

end

section

@[dart_ring_property]
theorem not_P_149_R_130 : ¬ P_149 R_130 := by
  dsimp [P_149]
  intro h
  have hinj : Function.Injective (ContinuousMap.const unitInterval : ℝ → R_130) := by
    intro a b hab
    have := congrFun (congrArg DFunLike.coe hab) ⟨0, unitInterval.zero_mem⟩
    simpa using this
  have hcr : Countable ℝ := @Function.Injective.countable _ _ h _ hinj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcr)

end

section

/-! ### `RING_000130` = `C([0,1], ℝ)` is not a UGP ring (`PROP_000157`)

DART: *"Easy to make functions which generate the same ideal, but one is positive, one is mixed
positive/negative, and a unit won't change one into the other."*

Take the two tents

  `p(x) = max 0 (1/4 − x)`  (supported on `[0, 1/4]`),
  `qq(x) = max 0 (x − 3/4)` (supported on `[3/4, 1]`),

and set `a = p + qq` (nonnegative) and `b = p − qq` (positive at `0`, negative at `1`).  The
clamped ramp `u(x) = min 1 (max (−1) (2 − 4x))` equals `1` on `[0, 1/4]` and `−1` on `[3/4, 1]`,
and `p`, `qq` vanish on the middle third where `u` interpolates, so

  `u · a = b` and `u · b = a`.

Hence `Ra = Rb`.  But `a = v · b` with `v` a **unit** is impossible: evaluating at `0` and `1`
gives `v 0 = 1` and `v 1 = −1`, so `v` vanishes somewhere by the intermediate value theorem on the
connected space `[0,1]`, contradicting invertibility (`u` itself is of course not a unit — it
vanishes at `1/2`). -/

namespace R_130

/-- The left tent `max 0 (1/4 − x)`. -/
noncomputable def pL : C(unitInterval, ℝ) :=
  ⟨fun x => max 0 (1 / 4 - (x : ℝ)), continuous_const.max (continuous_const.sub
    continuous_subtypeVal)⟩

/-- The right tent `max 0 (x − 3/4)`. -/
noncomputable def pR : C(unitInterval, ℝ) :=
  ⟨fun x => max 0 ((x : ℝ) - 3 / 4), continuous_const.max (continuous_subtypeVal.sub
    continuous_const)⟩

/-- The clamped ramp `min 1 (max (−1) (2 − 4x))`. -/
noncomputable def ramp : C(unitInterval, ℝ) :=
  ⟨fun x => min 1 (max (-1) (2 - 4 * (x : ℝ))),
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_const.mul continuous_subtypeVal)))⟩

/-- `a = p + qq`, everywhere nonnegative. -/
noncomputable def aF : C(unitInterval, ℝ) := pL + pR

/-- `b = p − qq`, positive at `0` and negative at `1`. -/
noncomputable def bF : C(unitInterval, ℝ) := pL - pR

theorem pL_eq_zero {x : unitInterval} (h : 1 / 4 ≤ (x : ℝ)) : pL x = 0 :=
  max_eq_left (by linarith)

theorem pR_eq_zero {x : unitInterval} (h : (x : ℝ) ≤ 3 / 4) : pR x = 0 :=
  max_eq_left (by linarith)

theorem ramp_eq_one {x : unitInterval} (h : (x : ℝ) ≤ 1 / 4) : ramp x = 1 := by
  change min 1 (max (-1) (2 - 4 * (x : ℝ))) = 1
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem ramp_eq_neg_one {x : unitInterval} (h : 3 / 4 ≤ (x : ℝ)) : ramp x = -1 := by
  change min 1 (max (-1) (2 - 4 * (x : ℝ))) = -1
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

theorem ramp_mul_aF : ramp * aF = bF := by
  ext x
  simp only [ContinuousMap.mul_apply, aF, bF, ContinuousMap.add_apply, ContinuousMap.sub_apply]
  rcases le_total ((x : ℝ)) (1 / 4) with h | h
  · rw [ramp_eq_one h, pR_eq_zero (by linarith)]; ring
  · rcases le_total ((x : ℝ)) (3 / 4) with h' | h'
    · rw [pL_eq_zero h, pR_eq_zero h']; ring
    · rw [ramp_eq_neg_one h', pL_eq_zero (by linarith)]; ring

theorem ramp_mul_bF : ramp * bF = aF := by
  ext x
  simp only [ContinuousMap.mul_apply, aF, bF, ContinuousMap.add_apply, ContinuousMap.sub_apply]
  rcases le_total ((x : ℝ)) (1 / 4) with h | h
  · rw [ramp_eq_one h, pR_eq_zero (by linarith)]; ring
  · rcases le_total ((x : ℝ)) (3 / 4) with h' | h'
    · rw [pL_eq_zero h, pR_eq_zero h']; ring
    · rw [ramp_eq_neg_one h', pL_eq_zero (by linarith)]; ring

theorem span_eq :
    {y : C(unitInterval, ℝ) | ∃ r, y = r * aF} = {y : C(unitInterval, ℝ) | ∃ r, y = r * bF} := by
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r * ramp, by rw [mul_assoc, ramp_mul_bF]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * ramp, by rw [mul_assoc, ramp_mul_aF]⟩

theorem aF_zero : aF ⟨0, unitInterval.zero_mem⟩ = 1 / 4 := by
  change max 0 (1 / 4 - (0 : ℝ)) + max 0 ((0 : ℝ) - 3 / 4) = 1 / 4
  rw [max_eq_right (by norm_num), max_eq_left (by norm_num)]
  norm_num

theorem bF_zero : bF ⟨0, unitInterval.zero_mem⟩ = 1 / 4 := by
  change max 0 (1 / 4 - (0 : ℝ)) - max 0 ((0 : ℝ) - 3 / 4) = 1 / 4
  rw [max_eq_right (by norm_num), max_eq_left (by norm_num)]
  norm_num

theorem aF_one : aF ⟨1, unitInterval.one_mem⟩ = 1 / 4 := by
  change max 0 (1 / 4 - (1 : ℝ)) + max 0 ((1 : ℝ) - 3 / 4) = 1 / 4
  rw [max_eq_left (by norm_num), max_eq_right (by norm_num)]
  norm_num

theorem bF_one : bF ⟨1, unitInterval.one_mem⟩ = -(1 / 4) := by
  change max 0 (1 / 4 - (1 : ℝ)) - max 0 ((1 : ℝ) - 3 / 4) = -(1 / 4)
  rw [max_eq_left (by norm_num), max_eq_right (by norm_num)]
  norm_num

/-- A unit of `C([0,1], ℝ)` is nowhere zero. -/
theorem apply_ne_zero_of_isUnit {v : C(unitInterval, ℝ)} (hv : IsUnit v) (x : unitInterval) :
    v x ≠ 0 := by
  obtain ⟨u, rfl⟩ := hv
  have h : ((u : C(unitInterval, ℝ)) * (↑u⁻¹ : C(unitInterval, ℝ))) = 1 := u.mul_inv
  have hx := congrArg (fun f : C(unitInterval, ℝ) => f x) h
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at hx
  exact left_ne_zero_of_mul_eq_one hx

end R_130

/-- The refutation, stated on the underlying `ContinuousMap` ring. -/
theorem not_P_157_continuousMap : ¬ P_157.left C(unitInterval, ℝ) := by
  intro h
  obtain ⟨v, hv, hvab⟩ := h R_130.aF R_130.bF R_130.span_eq
  -- `v 0 = 1`
  have h0 := congrArg (fun f : C(unitInterval, ℝ) => f ⟨0, unitInterval.zero_mem⟩) hvab
  simp only [ContinuousMap.mul_apply, R_130.aF_zero, R_130.bF_zero] at h0
  have hv0 : v ⟨0, unitInterval.zero_mem⟩ = 1 := by linarith
  -- `v 1 = -1`
  have h1 := congrArg (fun f : C(unitInterval, ℝ) => f ⟨1, unitInterval.one_mem⟩) hvab
  simp only [ContinuousMap.mul_apply, R_130.aF_one, R_130.bF_one] at h1
  have hv1 : v ⟨1, unitInterval.one_mem⟩ = -1 := by linarith
  -- IVT on the connected space `[0,1]`
  have hmem : (0 : ℝ) ∈ Set.Icc (v ⟨1, unitInterval.one_mem⟩) (v ⟨0, unitInterval.zero_mem⟩) := by
    rw [hv0, hv1]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ (f := fun y : unitInterval => v y)
    ⟨1, unitInterval.one_mem⟩ ⟨0, unitInterval.zero_mem⟩ v.continuous hmem
  exact R_130.apply_ne_zero_of_isUnit hv x hx

/-- **`PROP_000157` ("UGP ring") fails for `RING_000130`.** -/
@[dart_ring_property]
theorem not_P_157_left_R_130 : ¬ P_157.left R_130 := by
  unfold R_130
  exact not_P_157_continuousMap

end

end DartLean
