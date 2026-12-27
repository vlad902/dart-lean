module

public import DartLean.Slop.Rings.R_31.Ideals
public import DartLean.Slop.Rings.R_31.AnnihilatorChain
public import DartLean.Ring

@[expose] public section

/-! # Units of `RING_000031`: a support element with a fixed point blocks invertibility

Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**, Pitman
(1980), Example 1.36 (`R = KS/cKS`).  The unit theorem here is citation-free (it only uses that
the point `p` separates `G`):

* `le_apply_of_mul_eq_one`: if `mk U * mk V = 1` in `R`, then every `a` in the
  support of `U` or of `V` satisfies `a(y) ≥ y` for **all** real `y`.  At a position
  `x = g(p)` (`g ∈ T`), the pair `(a₀, b₀)` minimizing `b(x)`, then `a(b₀ x)`, is a unique
  product of the supports, so its coefficient in `UV` is nonzero; `a₀b₀ ∈ T` forces
  `a₀ b₀ = 1`.  Positions `p + q` (`q ∈ ℚ`) are dense, so continuity and `f(x+1) = f(x)+1`
  extend this to all of `ℝ`.
* **The fixed-point theorem** (`mul_ne_one_of_fixedPoint`): if `t ≠ 1` occurs in `u` and `t`
  has a fixed point `n ∈ (p, p + 1)`, then `u` has no right inverse.  Choose a position `x₀ < n`
  so close to `n` that every support element moving `n` up sends `x₀` above `n`; the pair
  maximizing `b(x₀)`, then `a(b₀ x₀)`, among support elements *fixing* `n` is again a unique
  product, `a₀ b₀ = 1` follows as before, but `a₀(b₀ x₀) ≥ t(b₀ x₀) > b₀ x₀ ≥ x₀`.

-/

namespace DartLean

universe u

namespace R_31

open AnalyticTrans Filter Topology

variable {prm : Param.{u}}

/-- Distinct elements of `S` take distinct values at every position `valP g`. -/
theorem apply_valP_injective {a b : S prm} (g : S prm)
    (h : (a : AnalyticTrans) (valP g) = (b : AnalyticTrans) (valP g)) : a = b := by
  have : valP (a * g) = valP (b * g) := by rw [valP_mul, valP_mul, h]
  exact mul_right_cancel' (valP_injective this)

/-- The augmentation of `mk f` is the coefficient of `1` in `f`. -/
theorem aug_mk_eq_coeff (f : KS prm) : aug prm (mk prm f) = f.coeff 1 := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, MonoidAlgebra.coeff_add, add_apply]
  | single s r =>
    rw [mk_single, map_mul, AlgHom.commutes, aug_basisElem, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hs : s = 1
    · simp [hs]
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]
      simp

/-- The `T`-coefficients of a product equal to `1`. -/
theorem coeff_mul_of_mk_mul_eq_one {U V : KS prm} (h : mk prm U * mk prm V = 1) {k : S prm}
    (hk : k ∈ T prm) [Decidable (k = 1)] : (U * V).coeff k = if k = 1 then 1 else 0 := by
  have h0 : mk prm (U * V - 1) = 0 := by rw [map_sub, map_mul, h, map_one, sub_self]
  have := (mk_eq_zero_iff _).1 h0 k hk
  rw [MonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single] at this
  rw [this]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · rw [ite_eq_right hk1, Finsupp.single_eq_of_ne hk1]

theorem coeff_one_ne_zero_of_mk_mul_eq_one {U V : KS prm} (h : mk prm U * mk prm V = 1) :
    U.coeff 1 ≠ 0 ∧ V.coeff 1 ≠ 0 := by
  have := congrArg (aug prm) h
  rw [map_mul, map_one, aug_mk_eq_coeff, aug_mk_eq_coeff] at this
  exact ⟨left_ne_zero_of_mul_eq_one this, right_ne_zero_of_mul_eq_one this⟩

/-- The version of `le_apply_of_mul_eq_one` at positions `valP g`, `g ∈ T`. -/
theorem le_apply_valP_of_mul_eq_one {U V : KS prm} (h : mk prm U * mk prm V = 1) {g : S prm}
    (hg : g ∈ T prm) :
    (∀ a ∈ U.coeff.support, valP g ≤ (a : AnalyticTrans) (valP g)) ∧
      ∀ b ∈ V.coeff.support, valP g ≤ (b : AnalyticTrans) (valP g) := by
  classical
  obtain ⟨hU1, hV1⟩ := coeff_one_ne_zero_of_mk_mul_eq_one h
  have h1U : (1 : S prm) ∈ U.coeff.support := Finsupp.mem_support_iff.2 hU1
  have h1V : (1 : S prm) ∈ V.coeff.support := Finsupp.mem_support_iff.2 hV1
  set x := valP g with hx
  obtain ⟨b₀, hb₀, hb₀min⟩ := V.coeff.support.exists_min_image
    (fun b : S prm => (b : AnalyticTrans) x) ⟨1, h1V⟩
  obtain ⟨a₀, ha₀, ha₀min⟩ := U.coeff.support.exists_min_image
    (fun a : S prm => (a : AnalyticTrans) ((b₀ : AnalyticTrans) x)) ⟨1, h1U⟩
  have hb₀x : (b₀ : AnalyticTrans) x ≤ x := hb₀min 1 h1V
  have ha₀x : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x) ≤ (b₀ : AnalyticTrans) x :=
    ha₀min 1 h1U
  have huniq : UniqueMul U.coeff.support V.coeff.support a₀ b₀ := by
    intro a b ha hb hab
    have e : (a : AnalyticTrans) ((b : AnalyticTrans) x)
        = (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x) := by
      have := congrArg (fun s : S prm => (s : AnalyticTrans) x) hab
      simpa using this
    have hbx : (b₀ : AnalyticTrans) x ≤ (b : AnalyticTrans) x := hb₀min b hb
    have hbeq : (b : AnalyticTrans) x = (b₀ : AnalyticTrans) x := by
      refine le_antisymm ?_ hbx
      by_contra hlt
      push Not at hlt
      have h1 : (a : AnalyticTrans) ((b₀ : AnalyticTrans) x) < (a : AnalyticTrans) ((b : AnalyticTrans) x) :=
        AnalyticTrans.lt_iff_lt.2 hlt
      have h2 : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x)
          ≤ (a : AnalyticTrans) ((b₀ : AnalyticTrans) x) := ha₀min a ha
      linarith
    have hbb : b = b₀ := apply_valP_injective g hbeq
    subst hbb
    exact ⟨mul_right_cancel' hab, rfl⟩
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  have hne : (U * V).coeff (a₀ * b₀) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha₀) (Finsupp.mem_support_iff.1 hb₀)
  have hT : a₀ * b₀ ∈ T prm := by
    rw [mem_T_iff_valP, valP_mul]
    have h1 : (b₀ : AnalyticTrans) prm.p ≤ (b₀ : AnalyticTrans) x :=
      AnalyticTrans.le_iff_le.2 (p_le_valP g)
    have h2 : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) prm.p)
        ≤ (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x) := AnalyticTrans.le_iff_le.2 h1
    have h3 : x < prm.p + 1 := hg
    rw [valP_def]
    linarith
  have h1 : a₀ * b₀ = 1 := by
    by_contra hne1
    rw [coeff_mul_of_mk_mul_eq_one h hT, ite_eq_right hne1] at hne
    exact hne rfl
  have ha₀1 : a₀ = 1 := eq_one_of_mul_eq_one h1
  have hb₀1 : b₀ = 1 := by rw [ha₀1, one_mul] at h1; exact h1
  subst ha₀1 hb₀1
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have := ha₀min a ha
    simpa using this
  · have := hb₀min b hb
    simpa using this

/-- Positions `p + q`, `q ∈ ℚ ∩ [0, 1)`, are dense: from `f ≥ id` at positions to `f ≥ id`. -/
theorem le_apply_of_le_apply_valP {f : AnalyticTrans}
    (h : ∀ g : S prm, g ∈ T prm → valP g ≤ f (valP g)) (y : ℝ) : y ≤ f y := by
  -- reduce to `y' ∈ [p, p + 1)`
  set k : ℤ := ⌊y - prm.p⌋ with hk
  set y' : ℝ := y - k with hy'
  have hk1 : (k : ℝ) ≤ y - prm.p := Int.floor_le _
  have hk2 : y - prm.p < k + 1 := Int.lt_floor_add_one _
  have hy'1 : prm.p ≤ y' := by rw [hy']; linarith
  have hy'2 : y' < prm.p + 1 := by rw [hy']; linarith
  suffices hy : y' ≤ f y' by
    have e : y = y' + k := by rw [hy']; ring
    rw [e, map_add_intCast]
    linarith
  by_contra hlt
  push Not at hlt
  have hcont : Continuous fun z => f z - z := f.continuous.sub continuous_id
  have hev : ∀ᶠ z in 𝓝 y', f z - z < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- a position in `(y' - ε, y']`
  obtain ⟨q, hq0, hq1, hq2⟩ : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < 1 ∧ dist (prm.p + q) y' < ε := by
    rcases eq_or_lt_of_le hy'1 with he | hlt'
    · exact ⟨0, le_rfl, by norm_num, by simp [← he, hε]⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show max 0 (y' - ε - prm.p) < y' - prm.p from max_lt (by linarith) (by linarith))
      refine ⟨q, ?_, by linarith, ?_⟩
      · have : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
        exact_mod_cast this
      · have h3 : y' - ε - prm.p < q := (le_max_right _ _).trans_lt hq1
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
  have hT : shiftS prm q hq0 ∈ T prm := shiftS_mem_T hq0 (by exact_mod_cast hq1)
  have h1 := h _ hT
  have h2 := hball hq2
  simp only [valP_def, coe_shiftS, shift_apply] at h1 h2
  linarith

/-- Support elements of a one-sided inverse pair are `≥ id` on all of `ℝ`. -/
theorem le_apply_of_mul_eq_one {U V : KS prm} (h : mk prm U * mk prm V = 1) :
    (∀ a ∈ U.coeff.support, ∀ y, y ≤ (a : AnalyticTrans) y) ∧
      ∀ b ∈ V.coeff.support, ∀ y, y ≤ (b : AnalyticTrans) y :=
  ⟨fun a ha => le_apply_of_le_apply_valP fun _ hg => (le_apply_valP_of_mul_eq_one h hg).1 a ha,
    fun b hb => le_apply_of_le_apply_valP fun _ hg => (le_apply_valP_of_mul_eq_one h hg).2 b hb⟩

/-- A position strictly between any `m ∈ [p, p + 1)` and `n ≤ p + 1`. -/
theorem exists_position_btwn {m n : ℝ} (hm : prm.p ≤ m) (hmn : m < n) (hn : n ≤ prm.p + 1) :
    ∃ g : S prm, g ∈ T prm ∧ m < valP g ∧ valP g < n := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show m - prm.p < n - prm.p by linarith)
  have hq0 : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  refine ⟨shiftS prm q hq0, shiftS_mem_T hq0 (by
    have : (q : ℝ) < 1 := by linarith
    exact_mod_cast this), ?_, ?_⟩ <;>
  · simp only [valP_def, coe_shiftS, shift_apply]; linarith

/-- **The fixed-point theorem.**  If `u` has a support element `t ≠ 1` with a fixed point in
`(p, p + 1)`, then `u` has no right inverse. -/
theorem mul_ne_one_of_fixedPoint {u : R_31 prm} {t : S prm} (ht1 : t ≠ 1)
    (htu : Tcoeff t u ≠ 0) {n : ℝ} (hn : prm.p < n) (hn1 : n < prm.p + 1)
    (htn : (t : AnalyticTrans) n = n) (v : R_31 prm) : u * v ≠ 1 := by
  classical
  intro huv
  set U := rep prm u
  set V := rep prm v
  have h : mk prm U * mk prm V = 1 := by simpa [U, V] using huv
  obtain ⟨hUid, hVid⟩ := le_apply_of_mul_eq_one h
  obtain ⟨hU1, hV1⟩ := coeff_one_ne_zero_of_mk_mul_eq_one h
  have h1U : (1 : S prm) ∈ U.coeff.support := Finsupp.mem_support_iff.2 hU1
  have h1V : (1 : S prm) ∈ V.coeff.support := Finsupp.mem_support_iff.2 hV1
  have htU : t ∈ U.coeff.support := Finsupp.mem_support_iff.2 htu
  -- the position `x₀`
  set F := U.coeff.support ∪ V.coeff.support
  set φ : S prm → ℝ := fun a => if n < (a : AnalyticTrans) n then
    ((a : AnalyticTrans)⁻¹) n else prm.p
  have hφ : ∀ a, φ a < n := by
    intro a
    simp only [φ]
    split_ifs with ha
    · have : (a : AnalyticTrans) (((a : AnalyticTrans)⁻¹) n) < (a : AnalyticTrans) n := by
        rw [apply_inv_apply]; exact ha
      exact AnalyticTrans.lt_iff_lt.1 this
    · exact hn
  set E := insert prm.p (F.image φ)
  have hEne : E.Nonempty := Finset.insert_nonempty _ _
  set m := E.max' hEne
  have hpm : prm.p ≤ m := E.le_max' _ (Finset.mem_insert_self _ _)
  have hmn : m < n := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hn
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      exact hφ a
  obtain ⟨g₀, hg₀T, hmx, hxn⟩ := exists_position_btwn hpm hmn hn1.le
  set x₀ := valP g₀
  have hpx : prm.p ≤ x₀ := p_le_valP g₀
  have hup : ∀ a ∈ F, n < (a : AnalyticTrans) n → n < (a : AnalyticTrans) x₀ := by
    intro a ha hna
    have h1 : φ a ≤ m := E.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
    have h2 : φ a = ((a : AnalyticTrans)⁻¹) n := by simp only [φ]; rw [ite_eq_left hna]
    have h3 : ((a : AnalyticTrans)⁻¹) n < x₀ := by linarith
    have := (AnalyticTrans.lt_iff_lt (f := (a : AnalyticTrans))).2 h3
    rwa [apply_inv_apply] at this
  have hidn : ∀ a ∈ F, n ≤ (a : AnalyticTrans) n := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hUid a ha n
    · exact hVid a ha n
  -- the elements fixing `n`
  set A' := U.coeff.support.filter (fun a : S prm => (a : AnalyticTrans) n = n)
  set B' := V.coeff.support.filter (fun b : S prm => (b : AnalyticTrans) n = n)
  have h1A' : (1 : S prm) ∈ A' := Finset.mem_filter.2 ⟨h1U, by simp⟩
  have h1B' : (1 : S prm) ∈ B' := Finset.mem_filter.2 ⟨h1V, by simp⟩
  obtain ⟨b₀, hb₀, hb₀max⟩ := B'.exists_max_image (fun b : S prm => (b : AnalyticTrans) x₀)
    ⟨1, h1B'⟩
  obtain ⟨a₀, ha₀, ha₀max⟩ := A'.exists_max_image
    (fun a : S prm => (a : AnalyticTrans) ((b₀ : AnalyticTrans) x₀)) ⟨1, h1A'⟩
  have hb₀n : (b₀ : AnalyticTrans) n = n := (Finset.mem_filter.1 hb₀).2
  have ha₀n : (a₀ : AnalyticTrans) n = n := (Finset.mem_filter.1 ha₀).2
  have hb₀x : (b₀ : AnalyticTrans) x₀ < n := by
    have := (AnalyticTrans.lt_iff_lt (f := (b₀ : AnalyticTrans))).2 hxn
    rwa [hb₀n] at this
  have ha₀x : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) < n := by
    have := (AnalyticTrans.lt_iff_lt (f := (a₀ : AnalyticTrans))).2 hb₀x
    rwa [ha₀n] at this
  have huniq : UniqueMul U.coeff.support V.coeff.support a₀ b₀ := by
    intro a b ha hb hab
    have e : (a : AnalyticTrans) ((b : AnalyticTrans) x₀)
        = (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := by
      have := congrArg (fun s : S prm => (s : AnalyticTrans) x₀) hab
      simpa using this
    have hbn : (b : AnalyticTrans) n = n := by
      by_contra hne
      have hlt : n < (b : AnalyticTrans) n :=
        lt_of_le_of_ne (hidn b (Finset.mem_union_right _ hb)) (Ne.symm hne)
      have h1 := hup b (Finset.mem_union_right _ hb) hlt
      have h2 := hUid a ha ((b : AnalyticTrans) x₀)
      linarith
    have hbx₀ : x₀ ≤ (b : AnalyticTrans) x₀ := hVid b hb x₀
    have han : (a : AnalyticTrans) n = n := by
      by_contra hne
      have hlt : n < (a : AnalyticTrans) n :=
        lt_of_le_of_ne (hidn a (Finset.mem_union_left _ ha)) (Ne.symm hne)
      have h1 := hup a (Finset.mem_union_left _ ha) hlt
      have h2 : (a : AnalyticTrans) x₀ ≤ (a : AnalyticTrans) ((b : AnalyticTrans) x₀) :=
        AnalyticTrans.le_iff_le.2 hbx₀
      linarith
    have hbB : b ∈ B' := Finset.mem_filter.2 ⟨hb, hbn⟩
    have haA : a ∈ A' := Finset.mem_filter.2 ⟨ha, han⟩
    have hb_le : (b : AnalyticTrans) x₀ ≤ (b₀ : AnalyticTrans) x₀ := hb₀max b hbB
    have hbeq : (b : AnalyticTrans) x₀ = (b₀ : AnalyticTrans) x₀ := by
      refine le_antisymm hb_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : (a : AnalyticTrans) ((b : AnalyticTrans) x₀)
          < (a : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := AnalyticTrans.lt_iff_lt.2 hlt
      have h2 : (a : AnalyticTrans) ((b₀ : AnalyticTrans) x₀)
          ≤ (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := ha₀max a haA
      linarith
    have hbb : b = b₀ := apply_valP_injective g₀ hbeq
    subst hbb
    exact ⟨mul_right_cancel' hab, rfl⟩
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  have hne : (U * V).coeff (a₀ * b₀) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 ha₀).1)
      (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hb₀).1)
  have hT : a₀ * b₀ ∈ T prm := by
    rw [mem_T_iff_valP, valP_mul]
    have h1 : (b₀ : AnalyticTrans) prm.p ≤ (b₀ : AnalyticTrans) x₀ :=
      AnalyticTrans.le_iff_le.2 hpx
    have h2 : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) prm.p)
        ≤ (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := AnalyticTrans.le_iff_le.2 h1
    rw [valP_def]
    linarith
  have h1 : a₀ * b₀ = 1 := by
    by_contra hne1
    rw [coeff_mul_of_mk_mul_eq_one h hT, ite_eq_right hne1] at hne
    exact hne rfl
  -- but `a₀ (b₀ x₀) ≥ t (b₀ x₀) > b₀ x₀ ≥ x₀`
  have htA : t ∈ A' := Finset.mem_filter.2 ⟨htU, htn⟩
  have hge : (t : AnalyticTrans) ((b₀ : AnalyticTrans) x₀)
      ≤ (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := ha₀max t htA
  have htgt : (b₀ : AnalyticTrans) x₀ < (t : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) := by
    refine lt_of_le_of_ne (hUid t htU _) fun he => ht1 ?_
    refine apply_valP_injective (b₀ * g₀) ?_
    rw [valP_mul]
    exact he.symm
  have hb₀ge : x₀ ≤ (b₀ : AnalyticTrans) x₀ := hVid b₀ (Finset.mem_filter.1 hb₀).1 x₀
  have heq : (a₀ : AnalyticTrans) ((b₀ : AnalyticTrans) x₀) = x₀ := by
    have := congrArg (fun s : S prm => (s : AnalyticTrans) x₀) h1
    simpa using this
  linarith

/-- An element with a fixed-point support element is not a unit. -/
theorem not_isUnit_of_fixedPoint {u : R_31 prm} {t : S prm} (ht1 : t ≠ 1)
    (htu : Tcoeff t u ≠ 0) {n : ℝ} (hn : prm.p < n) (hn1 : n < prm.p + 1)
    (htn : (t : AnalyticTrans) n = n) : ¬ IsUnit u := fun hu =>
  let ⟨v, hv⟩ := hu.exists_right_inv
  mul_ne_one_of_fixedPoint ht1 htu hn hn1 htn v hv

/-! ### Coefficients against a single basis element -/

theorem Tcoeff_mul_basisElem_mul {s σ : S prm} (hT : s * σ ∈ T prm) (w : R_31 prm) :
    Tcoeff (s * σ) (w * basisElem prm σ) = Tcoeff s w := by
  have hf : mk prm (rep prm w * MonoidAlgebra.single σ (1 : prm.K)) = w * basisElem prm σ := by
    rw [map_mul, mk_rep]; rfl
  rw [Tcoeff_eq hT hf, MonoidAlgebra.coeff_mul_single_eq_coeff_mul s
    (fun m' _ => ⟨fun h => mul_right_cancel' h, fun h => by rw [h]⟩), mul_one]
  rfl

theorem Tcoeff_basisElem_mul_mul {s σ : S prm} (hT : σ * s ∈ T prm) (w : R_31 prm) :
    Tcoeff (σ * s) (basisElem prm σ * w) = Tcoeff s w := by
  have hf : mk prm (MonoidAlgebra.single σ (1 : prm.K) * rep prm w) = basisElem prm σ * w := by
    rw [map_mul, mk_rep]; rfl
  rw [Tcoeff_eq hT hf, MonoidAlgebra.coeff_single_mul_eq_mul_coeff s
    (fun m' _ => ⟨fun h => mul_left_cancel' h, fun h => by rw [h]⟩), one_mul]
  rfl

end R_31

/-! ## Units and nilpotents of `RING_000031` (`SUB_2`, `SUB_3`)

Bergman's ring `R = KS/cKS` (Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes
in Mathematics **44**, Pitman (1980), Example 1.36) has `K`-basis `T`.  Call `s ∈ T`
*fixed-point-free* if `s(r) > r` for every real `r`.  Then

* **`SUB_3`**: `x` is nilpotent iff every basis element occurring in `x` is fixed-point-free
  (`R_31_mem_nilpotents_iff`); in particular the coefficient of `1` vanishes;
* **`SUB_2`**: `x` is a unit iff its augmentation is nonzero and every basis element `≠ 1`
  occurring in `x` is fixed-point-free (`R_31_mem_units_iff`), i.e. `R^× = K^×·(1 + Nil(R))`.

The hard half of `SUB_2` is the first part of this file: support elements of a unit are `≥ id`
(`le_apply_of_mul_eq_one`) and a support element `≠ 1` with a fixed point in `(p, p + 1)` blocks
invertibility (`not_isUnit_of_fixedPoint`).  The new ingredient here is the converse: an element
supported on fixed-point-free basis elements is nilpotent, because by compactness and
`s(r + 1) = s(r) + 1` each such `s` satisfies `s(r) ≥ r + ε` uniformly, so a product of
`k ≥ 1/ε` of them moves `p` to `≥ p + 1` and dies in `R`. -/

namespace R_31

open AnalyticTrans

variable {prm : Param.{u}}

/-- A fixed-point-free `f` moves every point up by a uniform `ε > 0`: `f - id` is continuous and
`1`-periodic, so its minimum over `[0, 1]` is a global minimum. -/
theorem exists_uniform_gap (f : AnalyticTrans) (hf : ∀ r, r < f r) :
    ∃ ε > 0, ∀ r, r + ε ≤ f r := by
  have hcont : ContinuousOn (fun r => f r - r) (Set.Icc (0 : ℝ) 1) :=
    (f.continuous.sub continuous_id).continuousOn
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont
  refine ⟨f m - m, by linarith [hf m], fun r => ?_⟩
  have hfr : Int.fract r ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  have h1 := hmin hfr
  simp only [Set.mem_ofPred_eq] at h1
  have h2 : f r = f (Int.fract r) + ⌊r⌋ := by
    conv_lhs => rw [← Int.fract_add_floor r]
    exact map_add_intCast f _ _
  have h3 : r = Int.fract r + ⌊r⌋ := (Int.fract_add_floor r).symm
  linarith

/-- A uniform gap for finitely many fixed-point-free elements. -/
theorem exists_uniform_gap_finset (F : Finset (S prm))
    (hF : ∀ s ∈ F, ∀ r, r < (s : AnalyticTrans) r) :
    ∃ ε > 0, ∀ s ∈ F, ∀ r, r + ε ≤ (s : AnalyticTrans) r := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F haF ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih fun s hs => hF s (Finset.mem_insert_of_mem hs)
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_uniform_gap (a : AnalyticTrans) (hF a (Finset.mem_insert_self _ _))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs r => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · linarith [h₂ r, min_le_right ε₁ ε₂]
    · linarith [h₁ s hs r, min_le_left ε₁ ε₂]

/-- `1 = basisElem 1` has `T`-coefficient `0` away from `1`. -/
theorem Tcoeff_one_of_ne {s : S prm} (hs : s ∈ T prm) (h1 : s ≠ 1) :
    Tcoeff s (1 : R_31 prm) = 0 := by
  rw [Tcoeff_eq hs (f := 1) (map_one _), MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne h1]

/-- Scalars have `T`-coefficient `0` away from `1`. -/
theorem Tcoeff_algebraMap_of_ne {s : S prm} (hs : s ∈ T prm) (h1 : s ≠ 1) (c : prm.K) :
    Tcoeff s (algebraMap prm.K (R_31 prm) c) = 0 := by
  have hf : mk prm (MonoidAlgebra.single 1 c) = algebraMap prm.K (R_31 prm) c := by
    have : MonoidAlgebra.single 1 c = algebraMap prm.K (KS prm) c := by
      rw [MonoidAlgebra.coe_algebraMap]; rfl
    rw [this, mk]
    rfl
  rw [Tcoeff_eq hs hf, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h1]

/-- The coefficient of `1` is the augmentation. -/
theorem Tcoeff_one_eq_aug (x : R_31 prm) : Tcoeff 1 x = aug prm x := by
  conv_rhs => rw [← mk_rep prm x]
  rw [aug_mk_eq_coeff]
  rfl

/-- **An element supported on fixed-point-free basis elements is nilpotent.** -/
theorem isNilpotent_of_forall_lt (y : R_31 prm)
    (h : ∀ s ∈ T prm, Tcoeff s y ≠ 0 → ∀ r, r < (s : AnalyticTrans) r) : IsNilpotent y := by
  classical
  set f := rep prm y with hfdef
  obtain ⟨ε, hε, hgap⟩ := exists_uniform_gap_finset (f.coeff.support.filter (· ∈ T prm))
    fun s hs => h s (Finset.mem_filter.1 hs).2 (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hs).1)
  -- every support element of `f ^ k` is outside `T` or moves every point up by `k ε`
  have key : ∀ k : ℕ, ∀ w ∈ (f ^ k).coeff.support,
      w ∉ T prm ∨ ∀ r, r + k * ε ≤ (w : AnalyticTrans) r := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [pow_zero] at hw
      have := MonoidAlgebra.support_coeff_one_subset hw
      rw [Finset.mem_one] at this
      subst this
      right
      intro r
      simp
    | succ k ih =>
      intro w hw
      rw [pow_succ] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hw)
      rcases ih a ha with haT | ha'
      · exact Or.inl (mul_notMem_T_of_left haT b)
      by_cases hbT : b ∈ T prm
      · right
        intro r
        have hb' := hgap b (Finset.mem_filter.2 ⟨hb, hbT⟩) r
        have := ha' ((b : AnalyticTrans) r)
        have hmono : (a : AnalyticTrans) (r + ε) ≤ (a : AnalyticTrans) ((b : AnalyticTrans) r) :=
          (a : AnalyticTrans).monotone hb'
        have ha2 := ha' (r + ε)
        simp only [Submonoid.coe_mul, AnalyticTrans.mul_apply]
        push_cast
        linarith
      · exact Or.inl (mul_notMem_T_of_right a hbT)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  have hy : y = mk prm f := (mk_rep prm y).symm
  rw [hy, ← map_pow, mk_eq_zero_iff]
  intro t ht
  by_contra hne
  rcases key k t (Finsupp.mem_support_iff.2 hne) with htT | ht'
  · exact htT ht
  · have h1 := ht' prm.p
    have hkε : 1 < k * ε := by
      rw [div_lt_iff₀ hε] at hk
      linarith
    exact absurd ht (by
      rw [mem_T]
      linarith)

/-- A support element with a fixed point somewhere has one in `(p, p + 1)`. -/
theorem exists_fixedPoint_Ioo {s : S prm} (hs1 : s ≠ 1) {y : ℝ}
    (hy : (s : AnalyticTrans) y = y) :
    ∃ n, prm.p < n ∧ n < prm.p + 1 ∧ (s : AnalyticTrans) n = n := by
  set k : ℤ := ⌈prm.p - y⌉
  refine ⟨y + k, ?_, ?_, ?_⟩
  · rcases (Int.le_ceil (prm.p - y)).lt_or_eq with hlt | heq
    · linarith
    · exfalso
      apply hs1
      apply eq_one_of_valP_eq
      have : prm.p = y + k := by rw [← heq]; ring
      rw [valP_def, this, map_add_intCast, hy]
  · linarith [Int.ceil_lt_add_one (prm.p - y)]
  · rw [map_add_intCast, hy]

end R_31

open R_31 in
/-- **`SUB_2` (units) for `RING_000031`**: `x` is a unit iff its augmentation (the coefficient of
the basis element `1`) is nonzero and every other basis element `s ∈ T` occurring in `x` is
fixed-point-free, `s(r) > r` for all `r ∈ ℝ`.  So `R^× = K^×·(1 + N)` with `N` the span of the
fixed-point-free basis elements, which is the set of nilpotents (`R_31_mem_nilpotents_iff`). -/
theorem R_31_mem_units_iff (prm : R_31.Param.{u}) (x : R_31 prm) :
    x ∈ units (R_31 prm) ↔ aug prm x ≠ 0 ∧
      ∀ s ∈ T prm, s ≠ 1 → Tcoeff s x ≠ 0 → ∀ r : ℝ, r < (s : AnalyticTrans) r := by
  simp only [units, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨fun h0 => ?_, fun s hsT hs1 hsx r => ?_⟩
    · obtain ⟨v, hv⟩ := hx.exists_right_inv
      have := congrArg (aug prm) hv
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    · obtain ⟨v, hv⟩ := hx.exists_right_inv
      have hmk : mk prm (rep prm x) * mk prm (rep prm v) = 1 := by rw [mk_rep, mk_rep, hv]
      have hle := (le_apply_of_mul_eq_one hmk).1 s (Tcoeff_ne_zero_mem_support hsx) r
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨n, hn, hn1, hfix⟩ := exists_fixedPoint_Ioo hs1 heq.symm
        exact not_isUnit_of_fixedPoint hs1 hsx hn hn1 hfix hx
  · rintro ⟨h0, hsupp⟩
    set z := x - algebraMap prm.K (R_31 prm) (aug prm x) with hz
    have hnil : IsNilpotent z := by
      refine isNilpotent_of_forall_lt z fun s hsT hsz => ?_
      by_cases hs1 : s = 1
      · exfalso
        subst hs1
        apply hsz
        rw [Tcoeff_one_eq_aug, hz, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply, sub_self]
      · refine hsupp s hsT hs1 ?_
        rwa [hz, Tcoeff_sub hsT, Tcoeff_algebraMap_of_ne hsT hs1, sub_zero] at hsz
    have hu : IsUnit (algebraMap prm.K (R_31 prm) (aug prm x)) :=
      (IsUnit.mk0 _ h0).map _
    have hxz : x = algebraMap prm.K (R_31 prm) (aug prm x) + z := by rw [hz]; abel
    rw [hxz]
    exact hnil.isUnit_add_left_of_commute hu (Algebra.commutes _ _).symm

open R_31 in
/-- `units (R_31 prm)` as a set (`R_31_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_31_units_eq (prm : R_31.Param.{u}) :
    (units (R_31 prm) : Set (R_31 prm)) =
      {x : R_31 prm | aug prm x ≠ 0 ∧ ∀ s ∈ T prm, s ≠ 1 → Tcoeff s x ≠ 0 → ∀ r : ℝ, r <
        (s : AnalyticTrans) r} :=
  Set.ext fun y => R_31_mem_units_iff (x := y)

open R_31 in
/-- **`SUB_3` (nilpotents) for `RING_000031`**: `x` is nilpotent iff every basis element `s ∈ T`
occurring in `x` is fixed-point-free, `s(r) > r` for all `r ∈ ℝ` (so `1` does not occur). -/
theorem R_31_mem_nilpotents_iff (prm : R_31.Param.{u}) (x : R_31 prm) :
    x ∈ nilpotents (R_31 prm) ↔
      ∀ s ∈ T prm, Tcoeff s x ≠ 0 → ∀ r : ℝ, r < (s : AnalyticTrans) r := by
  simp only [nilpotents, Set.mem_ofPred_eq]
  refine ⟨fun hx s hsT hsx => ?_, isNilpotent_of_forall_lt x⟩
  have haug : aug prm x = 0 := (hx.map (aug prm)).eq_zero
  by_cases hs1 : s = 1
  · subst hs1
    exact absurd (by rw [Tcoeff_one_eq_aug, haug]) hsx
  · have hu : (x + 1) ∈ units (R_31 prm) := hx.isUnit_add_one
    refine ((R_31_mem_units_iff prm (x + 1)).1 hu).2 s hsT hs1 ?_
    rwa [Tcoeff_add hsT, Tcoeff_one_of_ne hsT hs1, add_zero]

open R_31 in
/-- `nilpotents (R_31 prm)` as a set (`R_31_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_31_nilpotents_eq (prm : R_31.Param.{u}) :
    (nilpotents (R_31 prm) : Set (R_31 prm)) =
      {x : R_31 prm | ∀ s ∈ T prm, Tcoeff s x ≠ 0 → ∀ r : ℝ, r < (s : AnalyticTrans) r} :=
  Set.ext fun y => R_31_mem_nilpotents_iff (x := y)

end DartLean
