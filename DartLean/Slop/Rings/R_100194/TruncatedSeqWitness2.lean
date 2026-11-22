module

public import DartLean.Slop.Rings.R_100194.TruncatedSeqWitness
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.RingProperties.P_67.Def
public import Mathlib.RingTheory.Bezout

@[expose] public section

/-! # `K·1 + ⨁ᵢ K[t]/(t^{(i+1)²})`: T-nilpotent radical and Bézout

Continuation of `DartLean.Slop.Rings.R_100194.TruncatedSeqWitness` (the ring `R_100194.A K`).

* **`J(A)` is (left and right) T-nilpotent** (`P_97_left`, `P_97_right`): every element of `J(A)`
  has all coordinates in `(t)` and eventual constant `0`.  Given `a₀, a₁, … ∈ J(A)`, let `N` be the
  stabilization index of `a₀`; then `a₀ a₁ ⋯ a_{N²}` vanishes in coordinates `≥ N` (since `a₀` does)
  and in each coordinate `i < N` it is a product of `N² + 1 ≥ (i+1)²` elements of `(t)`.
* **`A` is Bézout** (`P_67_left`, `P_67_right`): the ideals of each `Aᵢ` form a chain, so for
  `x, y ∈ A` the element `d = x + w y`, with `wᵢ = 0` if `yᵢ ∈ (xᵢ)` and `wᵢ = 1` otherwise
  (eventually constant), generates `(xᵢ, yᵢ)` in every coordinate; an element whose coordinates
  are all multiples of the coordinates of `d` is a multiple of `d` in `A` (`mem_span_of_forall`). -/

universe u

namespace DartLean

namespace R_100194

open Polynomial

variable {K : Type u} [Field K]

/-! ### T-nilpotence of `J(A)` -/

theorem ev_mem_span_t_of_mem_jacobson {x : A K} (hx : x ∈ Ring.jacobson (A K)) (i : ℕ) :
    ev i x ∈ Ideal.span {t i} := by
  refine (mem_span_t_or_isUnit _).resolve_right fun hu => ?_
  rw [Ring.mem_jacobson_iff] at hx
  have h := (hx (-single i ↑hu.unit⁻¹)).map (ev i)
  rw [map_add, map_mul, map_neg, map_one, ev_apply (x := single _ _), single_apply,
    Pi.single_eq_same] at h
  have e : (ev i x * -(↑hu.unit⁻¹ : Coord K i) + 1 : Coord K i) = 0 := by
    linear_combination (-1 : Coord K i) * hu.mul_val_inv
  rw [e] at h
  exact not_isUnit_zero h

theorem not_isUnit_of_mem_span_t {i : ℕ} {z : Coord K i} (hz : z ∈ Ideal.span {t i}) :
    ¬ IsUnit z := fun hu => by
  have h1 := Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hz hu)
  have h2 := h1.pow ((i + 1) ^ 2)
  rw [t_pow_eq_zero_iff.mpr le_rfl] at h2
  exact not_isUnit_zero h2

/-- **`J(A)` is left T-nilpotent.** -/
theorem P_97_left : P_97.left (A K) := by
  intro f hf
  obtain ⟨c, N, hN⟩ := (f 0).property
  have hc : c = 0 := by
    by_contra hc
    have h := ev_mem_span_t_of_mem_jacobson (hf 0) N
    rw [ev_apply, hN N le_rfl] at h
    exact not_isUnit_of_mem_span_t h ((Ne.isUnit hc).map _)
  refine ⟨N ^ 2, ext fun i => ?_⟩
  rw [map_list_prod, List.map_ofFn, map_zero]
  rcases lt_or_ge i N with hi | hi
  · rw [List.prod_ofFn]
    have hmem : (∏ j : Fin (N ^ 2 + 1), (ev i ∘ fun j : Fin (N ^ 2 + 1) => f j) j) ∈
        ∏ _j : Fin (N ^ 2 + 1), Ideal.span {t i} :=
      Ideal.prod_mem_prod fun j _ => ev_mem_span_t_of_mem_jacobson (hf j) i
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Ideal.span_singleton_pow,
      t_pow_eq_zero_iff.mpr (by nlinarith), Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.mem_bot] at hmem
    exact hmem
  · rw [List.ofFn_succ, List.prod_cons]
    simp [hN i hi, hc]

/-- **`J(A)` is right T-nilpotent** (`A` is commutative). -/
theorem P_97_right : P_97.right (A K) :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_97_left

/-! ### Bézout -/

/-- Every element of `Coord K i` is `0` or `tᵏ` times a unit. -/
theorem eq_zero_or_eq_t_pow_mul_unit {i : ℕ} (a : Coord K i) :
    a = 0 ∨ ∃ k : ℕ, ∃ u : Coord K i, IsUnit u ∧ a = t i ^ k * u := by
  suffices h : ∀ j, ∀ a : Coord K i, a ∈ Ideal.span {t i ^ ((i + 1) ^ 2 - j)} →
      a = 0 ∨ ∃ k : ℕ, ∃ u : Coord K i, IsUnit u ∧ a = t i ^ k * u by
    refine h ((i + 1) ^ 2) a ?_
    rw [Nat.sub_self, pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  intro j
  induction j with
  | zero =>
    intro a ha
    left
    rwa [Nat.sub_zero, t_pow_eq_zero_iff.mpr le_rfl, Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.mem_bot] at ha
  | succ j ih =>
    intro a ha
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rcases mem_span_t_or_isUnit g with hg | hg
    · obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton'.mp hg
      apply ih
      rcases Nat.lt_or_ge j ((i + 1) ^ 2) with hj | hj
      · have key : (t i : Coord K i) ^ ((i + 1) ^ 2 - j) = t i ^ ((i + 1) ^ 2 - (j + 1)) * t i := by
          rw [← pow_succ]; congr 1; omega
        rw [key]
        exact Ideal.mem_span_singleton'.mpr ⟨g', by ring⟩
      · have key : (t i : Coord K i) ^ ((i + 1) ^ 2 - j) = t i ^ ((i + 1) ^ 2 - (j + 1)) := by
          congr 1; omega
        rw [key]
        exact Ideal.mem_span_singleton'.mpr ⟨g' * t i, by ring⟩
    · exact Or.inr ⟨_, g, hg, mul_comm _ _⟩

/-- The principal ideals of `Coord K i` form a chain. -/
theorem mem_span_or_mem_span {i : ℕ} (a b : Coord K i) :
    a ∈ Ideal.span {b} ∨ b ∈ Ideal.span {a} := by
  rcases eq_zero_or_eq_t_pow_mul_unit a with rfl | ⟨k, u, hu, rfl⟩
  · exact Or.inl (Ideal.zero_mem _)
  rcases eq_zero_or_eq_t_pow_mul_unit b with rfl | ⟨l, v, hv, rfl⟩
  · exact Or.inr (Ideal.zero_mem _)
  rcases le_total k l with hkl | hkl
  · refine Or.inr (Ideal.mem_span_singleton'.mpr ⟨t i ^ (l - k) * v * (↑hu.unit⁻¹ : Coord K i), ?_⟩)
    calc t i ^ (l - k) * v * ↑hu.unit⁻¹ * (t i ^ k * u)
        = t i ^ (l - k + k) * v * (u * ↑hu.unit⁻¹) := by ring
      _ = t i ^ l * v := by rw [IsUnit.mul_val_inv, Nat.sub_add_cancel hkl, mul_one]
  · refine Or.inl (Ideal.mem_span_singleton'.mpr ⟨t i ^ (k - l) * u * (↑hv.unit⁻¹ : Coord K i), ?_⟩)
    calc t i ^ (k - l) * u * ↑hv.unit⁻¹ * (t i ^ l * v)
        = t i ^ (k - l + l) * u * (v * ↑hv.unit⁻¹) := by ring
      _ = t i ^ k * u := by rw [IsUnit.mul_val_inv, Nat.sub_add_cancel hkl, mul_one]

open Classical in
/-- In `Coord K i`, `(a, b) = (a + w b)` where `w = 0` if `b ∈ (a)` and `w = 1` otherwise. -/
theorem mem_span_add {i : ℕ} (a b : Coord K i) :
    let d := a + b * (if b ∈ Ideal.span {a} then 0 else 1)
    a ∈ Ideal.span {d} ∧ b ∈ Ideal.span {d} := by
  intro d
  by_cases hb : b ∈ Ideal.span {a}
  · have hd : d = a := by simp [d, hb]
    rw [hd]
    exact ⟨Ideal.mem_span_singleton_self _, hb⟩
  · have hd : d = a + b := by simp [d, hb]
    rw [hd]
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ((mem_span_or_mem_span a b).resolve_right hb)
    have hr : ¬ IsUnit r := fun hr => hb (Ideal.mem_span_singleton'.mpr ⟨(↑hr.unit⁻¹ : Coord K i), by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]⟩)
    have hn : IsNilpotent r := ⟨(i + 1) ^ 2,
      pow_eq_zero_of_mem_span_t ((mem_span_t_or_isUnit r).resolve_right hr) le_rfl⟩
    have hu : IsUnit (r + 1) := hn.isUnit_add_one
    have hbd : b ∈ Ideal.span {r * b + b} := Ideal.mem_span_singleton'.mpr ⟨(↑hu.unit⁻¹ : Coord K i), by
      calc (↑hu.unit⁻¹ : Coord K i) * (r * b + b) = (↑hu.unit⁻¹ * (r + 1)) * b := by ring
        _ = b := by rw [IsUnit.val_inv_mul, one_mul]⟩
    exact ⟨Ideal.mul_mem_left _ r hbd, hbd⟩

/-- An element whose every coordinate is a multiple of the corresponding coordinate of `d` is a
multiple of `d`. -/
theorem mem_span_of_forall {z d : A K} (h : ∀ i, ev i z ∈ Ideal.span {ev i d}) :
    z ∈ Ideal.span {d} := by
  classical
  obtain ⟨c, N, hN⟩ := z.property
  obtain ⟨c', M, hM⟩ := d.property
  set L := max N M
  have hzL : ∀ i ≥ L, (z : ∀ i, Coord K i) i = algebraMap K _ c := fun i hi =>
    hN i (le_of_max_le_left hi)
  have hdL : ∀ i ≥ L, (d : ∀ i, Coord K i) i = algebraMap K _ c' := fun i hi =>
    hM i (le_of_max_le_right hi)
  have htail : c' = 0 → c = 0 := fun hc' => by
    have h1 := h L
    rw [ev_apply, ev_apply, hzL L le_rfl, hdL L le_rfl, hc', map_zero,
      Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at h1
    exact (algebraMap K (Coord K L)).injective (h1.trans (map_zero _).symm)
  let af : ∀ i, Coord K i := fun i =>
    if hi : i < L then Classical.choose (Ideal.mem_span_singleton'.mp (h i))
    else algebraMap K _ (c / c')
  have haf : af ∈ ring K := ⟨c / c', L, fun i hi => by simp [af, show ¬ i < L by omega]⟩
  refine Ideal.mem_span_singleton'.mpr ⟨⟨af, haf⟩, ext fun i => ?_⟩
  rw [map_mul]
  change af i * ev i d = ev i z
  by_cases hi : i < L
  · simp only [af, hi, dite_true]
    exact Classical.choose_spec (Ideal.mem_span_singleton'.mp (h i))
  · simp only [af, hi, dite_false, ev_apply]
    rw [hzL i (by omega), hdL i (by omega), ← map_mul]
    rcases eq_or_ne c' 0 with hc' | hc'
    · rw [htail hc', zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ hc']

/-- **`A` is Bézout.** -/
theorem P_67_left : P_67.left (A K) := by
  classical
  change IsBezout (A K)
  refine IsBezout.iff_span_pair_isPrincipal.mpr fun x y => ?_
  obtain ⟨c, N, hN⟩ := x.property
  obtain ⟨c', M, hM⟩ := y.property
  let wf : ∀ i, Coord K i := fun i =>
    if (y : ∀ i, Coord K i) i ∈ Ideal.span {(x : ∀ i, Coord K i) i} then 0 else 1
  have hwf : wf ∈ ring K := by
    refine ⟨if c ≠ 0 ∨ c' = 0 then 0 else 1, max N M, fun i hi => ?_⟩
    have hx := hN i (le_of_max_le_left hi)
    have hy := hM i (le_of_max_le_right hi)
    simp only [wf, hx, hy]
    by_cases hc : c = 0
    · by_cases hc' : c' = 0
      · simp [hc, hc']
      · simp [hc, hc']
    · have : algebraMap K (Coord K i) c' ∈ Ideal.span {algebraMap K (Coord K i) c} := by
        rw [Ideal.span_singleton_eq_top.mpr ((Ne.isUnit hc).map _)]
        exact Submodule.mem_top
      simp [hc, this]
  let w : A K := ⟨wf, hwf⟩
  refine ⟨x + y * w, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro z hz
    rcases hz with rfl | rfl
    · exact mem_span_of_forall fun i => (mem_span_add (ev i z) (ev i y)).1
    · exact mem_span_of_forall fun i => (mem_span_add (ev i x) (ev i z)).2
  · rw [Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- **`A` is Bézout** (right version; `A` is commutative). -/
theorem P_67_right : P_67.right (A K) :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_67_left

end R_100194

end DartLean
