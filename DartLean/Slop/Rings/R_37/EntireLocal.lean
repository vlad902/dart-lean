module

public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Rings.R_37.MittagLeffler

@[expose] public section

namespace DartLean

open Filter Topology

/-! # Local rings of the ring of entire functions at points

For `s ∈ ℂ`, `R_37.localAt s` is the localization of the ring of entire functions `R_37` at the
maximal ideal `{f | f s = 0}`, realised as the subalgebra of the fraction field consisting of
quotients `a / u` with `u s ≠ 0`.  We prove:

* `R_37.div_mem_localAt` — the **division lemma**: `b / a ∈ localAt s` as soon as `a ≠ 0` and
  `ord_s a ≤ ord_s b`;
* `R_37.isPrincipalIdealRing_localAt` — each `localAt s` is a PID (in fact a DVR with uniformizer
  `z - s`);
* `R_37.mem_range_of_forall_mem_localAt` — `⋂ s, localAt s = R_37` (a meromorphic function that is
  holomorphic at every point is entire: divisibility is detected by vanishing orders);
* `R_37.exists_interp_localAt` — **interpolation**: local elements at all points can be matched
  modulo any nonzero `d` by a single entire function (Mittag-Leffler,
  `DartLean.R_37.exists_entire_interp`).

These are exactly the hypotheses of `DartLean.finite_integralClosure_of_local`.
-/

namespace R_37

/-- The fraction field of the ring of entire functions (the meromorphic functions). -/
local notation "𝕂" => FractionRing R_37

/-- The vanishing order of an entire function at `s`. -/
noncomputable abbrev ord (s : ℂ) (a : R_37) : ℕ∞ := analyticOrderAt (a : ℂ → ℂ) s

theorem ord_mul (s : ℂ) (a b : R_37) : ord s (a * b) = ord s a + ord s b :=
  R_37.analyticOrderAt_mul (R_37.differentiable a) (R_37.differentiable b) s

theorem ord_eq_zero {s : ℂ} {u : R_37} (hu : (u : ℂ → ℂ) s ≠ 0) : ord s u = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr hu)

theorem exists_ne_zero_of_ne_zero {a : R_37} (ha : a ≠ 0) : ∃ z, (a : ℂ → ℂ) z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact ha (R_37.eq_zero_iff.mpr hc)

theorem ne_zero_of_apply_ne_zero {a : R_37} {s : ℂ} (ha : (a : ℂ → ℂ) s ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact ha rfl

theorem ord_ne_top (s : ℂ) {a : R_37} (ha : a ≠ 0) : ord s a ≠ ⊤ :=
  R_37.analyticOrderAt_ne_top (R_37.differentiable a) (exists_ne_zero_of_ne_zero ha) s

/-- The entire function `z ↦ z - s`. -/
def X (s : ℂ) : R_37 := ⟨fun z => z - s, by
  change Differentiable ℂ fun z : ℂ => z - s
  fun_prop⟩

theorem coe_X_pow (s : ℂ) (k : ℕ) : ((X s ^ k : R_37) : ℂ → ℂ) = fun z => (z - s) ^ k := by
  funext z
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, R_37.coe_mul]
      simp only [ih, pow_succ]
      rfl

/-- If `a` vanishes to order at least `k` at `s`, then `(z - s) ^ k` divides `a`. -/
theorem exists_eq_X_pow_mul (a : R_37) (s : ℂ) (k : ℕ) (hk : (k : ℕ∞) ≤ ord s a) :
    ∃ a₁ : R_37, a = X s ^ k * a₁ := by
  obtain ⟨h, hh, he⟩ := R_37.exists_mul_of_analyticOrderAt_le (R_37.differentiable a)
    (g := fun z => (z - s) ^ k) (by fun_prop) ⟨s + 1, by simp⟩ fun w => by
      rw [analyticOrderAt_sub_const_pow]
      split_ifs with hw
      · subst hw; exact hk
      · exact zero_le
  refine ⟨⟨h, hh⟩, R_37.ext fun z => ?_⟩
  rw [R_37.coe_mul, coe_X_pow]
  exact congrFun he z

/-- **Division lemma.** If `a ≠ 0` vanishes at `s` to order at most that of `b`, then the
quotient `b / a` is regular at `s`. -/
theorem div_mem_localAt_aux {a b : R_37} (s : ℂ) (ha : a ≠ 0) (hab : ord s a ≤ ord s b) :
    ∃ a₁ b₁ : R_37, (a₁ : ℂ → ℂ) s ≠ 0 ∧ b * a₁ = b₁ * a := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ord_ne_top s ha)
  obtain ⟨a₁, rfl⟩ := exists_eq_X_pow_mul a s k hk.le
  obtain ⟨b₁, rfl⟩ := exists_eq_X_pow_mul b s k (hk.le.trans hab)
  have hX : ord s (X s ^ k) = k := by
    rw [ord, coe_X_pow, analyticOrderAt_sub_const_pow, ite_eq_left rfl]
  have h1 : ord s a₁ = 0 := by
    rw [ord_mul, hX] at hk
    exact (WithTop.add_left_inj (ENat.natCast_ne_top k)).mp (hk.symm.trans (add_zero _).symm)
  refine ⟨a₁, b₁, (analyticOrderAt_eq_zero.mp h1).resolve_left
    (not_not.mpr ((R_37.differentiable a₁).analyticAt s)), by ring⟩

/-- The **local ring of `R_37` at the point `s`**: quotients `a / u` of entire functions with
`u s ≠ 0`, inside the fraction field. -/
def localAt (s : ℂ) : Subalgebra R_37 𝕂 where
  carrier := {x | ∃ a u : R_37, (u : ℂ → ℂ) s ≠ 0 ∧ x * algebraMap R_37 𝕂 u = algebraMap R_37 𝕂 a}
  mul_mem' := by
    rintro x y ⟨a, u, hu, hx⟩ ⟨b, v, hv, hy⟩
    refine ⟨a * b, u * v, by simpa using mul_ne_zero hu hv, ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, u, hu, hx⟩ ⟨b, v, hv, hy⟩
    refine ⟨a * v + b * u, u * v, by simpa using mul_ne_zero hu hv, ?_⟩
    simp only [map_add, map_mul, ← hx, ← hy]
    ring
  algebraMap_mem' r := ⟨r, 1, by simp, by simp⟩

theorem mem_localAt {s : ℂ} {x : 𝕂} : x ∈ localAt s ↔
    ∃ a u : R_37, (u : ℂ → ℂ) s ≠ 0 ∧ x * algebraMap R_37 𝕂 u = algebraMap R_37 𝕂 a :=
  Iff.rfl

theorem algebraMap_ne_zero {a : R_37} (ha : a ≠ 0) : algebraMap R_37 𝕂 a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R_37 𝕂)).mpr ha

theorem inv_mem_localAt {s : ℂ} {u : R_37} (hu : (u : ℂ → ℂ) s ≠ 0) :
    (algebraMap R_37 𝕂 u)⁻¹ ∈ localAt s :=
  ⟨1, u, hu, by rw [map_one, inv_mul_cancel₀ (algebraMap_ne_zero (ne_zero_of_apply_ne_zero hu))]⟩

/-- **Division lemma.** If `a ≠ 0` vanishes at `s` to order at most that of `b`, then `b / a` is
regular at `s`. -/
theorem div_mem_localAt {a b : R_37} (s : ℂ) (ha : a ≠ 0) (hab : ord s a ≤ ord s b) :
    algebraMap R_37 𝕂 b / algebraMap R_37 𝕂 a ∈ localAt s := by
  obtain ⟨a₁, b₁, ha₁, he⟩ := div_mem_localAt_aux s ha hab
  refine ⟨b₁, a₁, ha₁, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (algebraMap_ne_zero ha), ← map_mul, ← map_mul, he]

/-- **`⋂ s, localAt s = R_37`**: a quotient of entire functions regular at every point is
entire. -/
theorem mem_range_of_forall_mem_localAt (x : 𝕂) (hx : ∀ s, x ∈ localAt s) :
    x ∈ (algebraMap R_37 𝕂).range := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R_37) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hle : ∀ s, analyticOrderAt (b : ℂ → ℂ) s ≤ analyticOrderAt (a : ℂ → ℂ) s := by
    intro s
    obtain ⟨c, u, hu, he⟩ := hx s
    have he' : a * u = b * c := by
      apply IsFractionRing.injective R_37 𝕂
      rw [map_mul, map_mul, ← he]
      field_simp [algebraMap_ne_zero hb0]
    have h := congrArg (ord s) he'
    rw [ord_mul, ord_mul, ord_eq_zero hu, add_zero] at h
    change ord s b ≤ ord s a
    rw [h]
    exact le_self_add
  obtain ⟨h, hh, he⟩ := R_37.exists_mul_of_analyticOrderAt_le (R_37.differentiable a)
    (R_37.differentiable b) (exists_ne_zero_of_ne_zero hb0) hle
  have hab : a = b * ⟨h, hh⟩ := R_37.ext fun z => congrFun he z
  refine ⟨⟨h, hh⟩, ?_⟩
  rw [hab, map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero hb0)]

/-- **Interpolation against the local rings** (Mittag-Leffler): for `d ≠ 0` and local elements
`x s ∈ localAt s` at every point there is an entire `T` with `T - x s ∈ d • localAt s` for all
`s`. -/
theorem exists_interp_localAt (d : R_37) (hd : d ≠ 0) (x : ℂ → 𝕂)
    (hx : ∀ s, x s ∈ localAt s) :
    ∃ T : R_37, ∀ s, ∃ y ∈ localAt s,
      algebraMap R_37 𝕂 T - x s = algebraMap R_37 𝕂 d * y := by
  choose a u hu hxu using hx
  have hψ : ∀ ζ, AnalyticAt ℂ (fun z => (a ζ : ℂ → ℂ) z / (u ζ : ℂ → ℂ) z) ζ := fun ζ =>
    ((R_37.differentiable (a ζ)).analyticAt ζ).div
      ((R_37.differentiable (u ζ)).analyticAt ζ) (hu ζ)
  obtain ⟨T, hT, hord⟩ := R_37.exists_entire_interp (R_37.differentiable d)
    (exists_ne_zero_of_ne_zero hd) (fun ζ z => (a ζ : ℂ → ℂ) z / (u ζ : ℂ → ℂ) z)
    (fun ζ _ => hψ ζ)
  let T' : R_37 := ⟨T, hT⟩
  refine ⟨T', fun s => ?_⟩
  set e : R_37 := T' * u s - a s with he
  have hev : (e : ℂ → ℂ) =ᶠ[𝓝 s]
      (u s : ℂ → ℂ) * fun z => T z - (a s : ℂ → ℂ) z / (u s : ℂ → ℂ) z := by
    have hne : ∀ᶠ z in 𝓝 s, (u s : ℂ → ℂ) z ≠ 0 :=
      (R_37.differentiable (u s)).continuous.continuousAt.eventually_ne (hu s)
    filter_upwards [hne] with z hz
    simp only [he, T', AddSubgroupClass.coe_sub, R_37.coe_mul, Pi.sub_apply, Pi.mul_apply]
    field_simp
  have hle : ord s d ≤ ord s e := by
    change analyticOrderAt _ s ≤ analyticOrderAt _ s
    have hg : AnalyticAt ℂ (fun z => T z - (a s : ℂ → ℂ) z / (u s : ℂ → ℂ) z) s :=
      (hT.analyticAt s).sub (hψ s)
    rw [analyticOrderAt_congr hev, _root_.analyticOrderAt_mul
      ((R_37.differentiable (u s)).analyticAt s) hg]
    exact le_add_of_nonneg_of_le zero_le (hord s)
  refine ⟨algebraMap R_37 𝕂 e / algebraMap R_37 𝕂 d * (algebraMap R_37 𝕂 (u s))⁻¹,
    mul_mem (div_mem_localAt s hd hle) (inv_mem_localAt (hu s)), ?_⟩
  have hu0 := algebraMap_ne_zero (ne_zero_of_apply_ne_zero (hu s))
  have hd0 := algebraMap_ne_zero hd
  have hxs : x s = algebraMap R_37 𝕂 (a s) / algebraMap R_37 𝕂 (u s) := by
    rw [eq_div_iff hu0, hxu s]
  rw [hxs, he, map_sub, map_mul]
  field_simp

/-- The local ring of the entire functions at a point is a **principal ideal domain**: every
nonzero ideal is generated by any of its elements of minimal vanishing order. -/
instance isPrincipalIdealRing_localAt (s : ℂ) : IsPrincipalIdealRing (localAt s) := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_isPrincipal
  classical
  -- A nonzero numerator of a nonzero local element.
  have hnum : ∀ y : localAt s, y ≠ 0 → ∀ b v : R_37, (v : ℂ → ℂ) s ≠ 0 →
      (y : 𝕂) * algebraMap R_37 𝕂 v = algebraMap R_37 𝕂 b → b ≠ 0 := by
    rintro y hy0 b v hv hye rfl
    rw [map_zero, mul_eq_zero] at hye
    rcases hye with h | h
    · exact hy0 (Subtype.ext h)
    · exact algebraMap_ne_zero (ne_zero_of_apply_ne_zero hv) h
  let Q : ℕ → Prop := fun k => ∃ y ∈ I, ∃ a u : R_37, a ≠ 0 ∧ (u : ℂ → ℂ) s ≠ 0 ∧
    (y : 𝕂) * algebraMap R_37 𝕂 u = algebraMap R_37 𝕂 a ∧ ord s a = k
  have hQ : ∃ k, Q k := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨a, u, hu, he⟩ := x.property
    have ha := hnum x hx0 a u hu he
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ord_ne_top s ha)
    exact ⟨k, x, hxI, a, u, ha, hu, he, hk.symm⟩
  obtain ⟨x₀, hx₀I, a₀, u₀, ha₀, hu₀, he₀, hk₀⟩ := Nat.find_spec hQ
  refine ⟨⟨x₀, le_antisymm (fun y hyI => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hx₀I)⟩⟩
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  obtain ⟨b, v, hv, hye⟩ := y.property
  have hb := hnum y hy0 b v hv hye
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ord_ne_top s hb)
  have hkm : Nat.find hQ ≤ m := Nat.find_min' hQ ⟨y, hyI, b, v, hb, hv, hye, hm.symm⟩
  have hle : ord s (a₀ * v) ≤ ord s (b * u₀) := by
    rw [ord_mul, ord_mul, ord_eq_zero hv, ord_eq_zero hu₀, add_zero, add_zero, hk₀, ← hm]
    exact_mod_cast hkm
  have hq := div_mem_localAt s (mul_ne_zero ha₀ (ne_zero_of_apply_ne_zero hv)) hle
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  have hu0 := algebraMap_ne_zero (ne_zero_of_apply_ne_zero hu₀)
  have hv0 := algebraMap_ne_zero (ne_zero_of_apply_ne_zero hv)
  have ha0 := algebraMap_ne_zero ha₀
  have hx₀ : (x₀ : 𝕂) = algebraMap R_37 𝕂 a₀ / algebraMap R_37 𝕂 u₀ := by
    rw [eq_div_iff hu0, he₀]
  have hy : (y : 𝕂) = algebraMap R_37 𝕂 b / algebraMap R_37 𝕂 v := by
    rw [eq_div_iff hv0, hye]
  rw [Subalgebra.coe_mul, hx₀, hy]
  change algebraMap R_37 𝕂 (b * u₀) / algebraMap R_37 𝕂 (a₀ * v) *
    (algebraMap R_37 𝕂 a₀ / algebraMap R_37 𝕂 u₀) = _
  rw [map_mul, map_mul]
  field_simp

end R_37

end DartLean
