module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-! # Cohn's embedding theorem, part 1: the `t`-trick valuation on `R[t, t⁻¹]`

Lichtman's `t`-trick (Cohn, *Skew Fields* (1995), p. 87): for a ring `R` with a valuation `v`,
extend `v` to the Laurent polynomial ring `B = R[t, t⁻¹]` (`t` central) by
`ṽ(Σ tⁱ xᵢ) = min (v xᵢ + i)`. This file proves that `ṽ` (`lval`) is again a valuation
(`lval_mul`), following Cohn's "least index" argument, and sets up the index set `lead v p` of
the terms of `p` realising the minimum, with its least/greatest elements `bot`/`top`.

The hypotheses of the whole development are `Separated` and `LeadingRightOre`;
`LeadingLeftOre` is the mirror image, which is
what Mathlib's (left) `OreLocalization` consumes.
-/

namespace DartLean.CohnEmbedding

universe u

open AddMonoidAlgebra

variable {R : Type u} [Ring R]

/-- `v` is **separated**: only `0` has value `⊤`. (Verbatim copy of `DartLean.R_205.Separated`.) -/
def Separated (v : AddValuation R (WithTop ℤ)) : Prop :=
  ∀ x : R, v x = ⊤ → x = 0

/-- The associated graded ring of `v` satisfies the **right Ore condition**, stated on leading
terms. (Verbatim copy of `DartLean.R_205.LeadingRightOre`.) -/
def LeadingRightOre (v : AddValuation R (WithTop ℤ)) : Prop :=
  ∀ x y : R, x ≠ 0 → y ≠ 0 →
    ∃ x' y' : R, x' ≠ 0 ∧ y' ≠ 0 ∧ v (x * x') < v (x * x' - y * y')

/-- The mirror image of `LeadingRightOre`: left multiples with equal leading forms. -/
def LeadingLeftOre (v : AddValuation R (WithTop ℤ)) : Prop :=
  ∀ x y : R, x ≠ 0 → y ≠ 0 →
    ∃ x' y' : R, x' ≠ 0 ∧ y' ≠ 0 ∧ v (x' * x) < v (x' * x - y' * y)

/-- Laurent polynomials `R[t, t⁻¹]` over a (noncommutative) ring, `t` central. -/
abbrev Lau (R : Type u) [Ring R] := AddMonoidAlgebra R ℤ

/-! ### Small arithmetic helpers in `WithTop ℤ` -/

theorem wt_le_sum_add (v : AddValuation R (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → R)
    {c : WithTop ℤ} {n : ℤ} (h : ∀ i ∈ s, c ≤ v (f i) + n) : c ≤ v (∑ i ∈ s, f i) + n := by
  refine Finset.sum_induction f (fun x => c ≤ v x + n) (fun a b ha hb => ?_) ?_ h
  · calc c ≤ min (v a) (v b) + n := by rw [← min_add_add_right]; exact le_min ha hb
      _ ≤ v (a + b) + n := by gcongr; exact v.map_add a b
  · simp

theorem wt_lt_sum_add (v : AddValuation R (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → R)
    {c : WithTop ℤ} (hc : c ≠ ⊤) {n : ℤ} (h : ∀ i ∈ s, c < v (f i) + n) :
    c < v (∑ i ∈ s, f i) + n := by
  refine Finset.sum_induction f (fun x => c < v x + n) (fun a b ha hb => ?_) ?_ h
  · calc c < min (v a) (v b) + n := by rw [← min_add_add_right]; exact lt_min ha hb
      _ ≤ v (a + b) + n := by gcongr; exact v.map_add a b
  · simpa using hc.lt_top

variable (v : AddValuation R (WithTop ℤ))

/-! ### The valuation `ṽ` on `R[t, t⁻¹]` -/

/-- Lichtman's extension `ṽ(Σ tⁱ xᵢ) = min (v xᵢ + i)` of `v` to `R[t, t⁻¹]`. -/
noncomputable def lval (p : Lau R) : WithTop ℤ :=
  p.coeff.support.inf fun i => v (p.coeff i) + (i : WithTop ℤ)

theorem lval_le (p : Lau R) (i : ℤ) : lval v p ≤ v (p.coeff i) + i := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.inf_le (f := fun i => v (p.coeff i) + (i : WithTop ℤ)) h
  · rw [Finsupp.notMem_support_iff.mp h, AddValuation.map_zero, top_add]; exact le_top

theorem le_lval {p : Lau R} {c : WithTop ℤ} (h : ∀ i, c ≤ v (p.coeff i) + i) : c ≤ lval v p :=
  Finset.le_inf fun i _ => h i

@[simp] theorem lval_zero : lval v (0 : Lau R) = ⊤ := by
  simp [lval]

theorem min_le_lval_add (p q : Lau R) : min (lval v p) (lval v q) ≤ lval v (p + q) :=
  le_lval v fun i => by
    rw [coeff_add, Finsupp.add_apply]
    calc min (lval v p) (lval v q) ≤ min (v (p.coeff i) + i) (v (q.coeff i) + i) :=
          min_le_min (lval_le v p i) (lval_le v q i)
      _ = min (v (p.coeff i)) (v (q.coeff i)) + i := min_add_add_right _ _ _
      _ ≤ v (p.coeff i + q.coeff i) + i := by gcongr; exact v.map_add _ _

@[simp] theorem lval_neg (p : Lau R) : lval v (-p) = lval v p := by
  simp [lval, coeff_neg, AddValuation.map_neg]

theorem min_le_lval_sub (p q : Lau R) : min (lval v p) (lval v q) ≤ lval v (p - q) := by
  rw [sub_eq_add_neg, ← lval_neg v q]; exact min_le_lval_add v p (-q)

theorem lval_sub_comm (p q : Lau R) : lval v (p - q) = lval v (q - p) := by
  rw [← lval_neg, neg_sub]

@[simp] theorem lval_single (i : ℤ) (r : R) : lval v (single i r) = v r + i := by
  by_cases hr : r = 0
  · simp [hr]
  · simp [lval, coeff_single, Finsupp.support_single, hr]

variable {v}

theorem exists_lval_eq {p : Lau R} (hp : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧ lval v p = v (p.coeff i) + i := by
  have hne : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hp
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf _ hne fun i => v (p.coeff i) + (i : WithTop ℤ)
  exact ⟨i, Finsupp.mem_support_iff.mp hi, h⟩

theorem add_coe_ne_top {a : WithTop ℤ} (ha : a ≠ ⊤) (i : ℤ) : a + i ≠ ⊤ :=
  WithTop.add_ne_top.mpr ⟨ha, WithTop.coe_ne_top⟩

theorem val_ne_top (hsep : Separated v) {x : R} (hx : x ≠ 0) : v x ≠ ⊤ :=
  fun h => hx (hsep x h)

theorem lval_ne_top (hsep : Separated v) {p : Lau R} (hp : p ≠ 0) : lval v p ≠ ⊤ := by
  obtain ⟨i, hi, h⟩ := exists_lval_eq (v := v) hp
  rw [h]; exact add_coe_ne_top (val_ne_top hsep hi) i

theorem lval_eq_top_iff (hsep : Separated v) {p : Lau R} : lval v p = ⊤ ↔ p = 0 :=
  ⟨fun h => by_contra fun hp => lval_ne_top hsep hp h, fun h => h ▸ lval_zero v⟩

/-! ### The index set of leading terms -/

open Classical in
/-- The indices `i` at which `v (pᵢ) + i` attains `ṽ p`. -/
noncomputable def lead (v : AddValuation R (WithTop ℤ)) (p : Lau R) : Finset ℤ :=
  p.coeff.support.filter fun i => v (p.coeff i) + i = lval v p

theorem mem_lead {p : Lau R} {i : ℤ} :
    i ∈ lead v p ↔ p.coeff i ≠ 0 ∧ v (p.coeff i) + i = lval v p := by
  classical
  simp [lead]

theorem lead_nonempty {p : Lau R} (hp : p ≠ 0) : (lead v p).Nonempty := by
  obtain ⟨i, hi, h⟩ := exists_lval_eq (v := v) hp
  exact ⟨i, mem_lead.mpr ⟨hi, h.symm⟩⟩

theorem lval_lt_of_notMem_lead (hsep : Separated v) {p : Lau R} (hp : p ≠ 0) {i : ℤ}
    (hi : i ∉ lead v p) : lval v p < v (p.coeff i) + i := by
  refine lt_of_le_of_ne (lval_le v p i) fun h => ?_
  by_cases h0 : p.coeff i = 0
  · rw [h0, AddValuation.map_zero, top_add] at h
    exact lval_ne_top hsep hp h
  · exact hi (mem_lead.mpr ⟨h0, h.symm⟩)

open Classical in
/-- Least index of a leading term. -/
noncomputable def bot (v : AddValuation R (WithTop ℤ)) (p : Lau R) : ℤ :=
  if h : p = 0 then 0 else (lead v p).min' (lead_nonempty h)

open Classical in
/-- Greatest index of a leading term. -/
noncomputable def top (v : AddValuation R (WithTop ℤ)) (p : Lau R) : ℤ :=
  if h : p = 0 then 0 else (lead v p).max' (lead_nonempty h)

theorem bot_mem_lead {p : Lau R} (hp : p ≠ 0) : bot v p ∈ lead v p := by
  classical rw [bot, dite_eq_right hp]; exact Finset.min'_mem _ _

theorem top_mem_lead {p : Lau R} (hp : p ≠ 0) : top v p ∈ lead v p := by
  classical rw [top, dite_eq_right hp]; exact Finset.max'_mem _ _

theorem bot_le_of_mem {p : Lau R} {i : ℤ} (hi : i ∈ lead v p) : bot v p ≤ i := by
  have hp : p ≠ 0 := by rintro rfl; simp [mem_lead] at hi
  classical rw [bot, dite_eq_right hp]; exact Finset.min'_le _ _ hi

theorem le_top_of_mem {p : Lau R} {i : ℤ} (hi : i ∈ lead v p) : i ≤ top v p := by
  have hp : p ≠ 0 := by rintro rfl; simp [mem_lead] at hi
  classical rw [top, dite_eq_right hp]; exact Finset.le_max' _ _ hi

theorem lval_lt_of_lt_bot (hsep : Separated v) {p : Lau R} (hp : p ≠ 0) {i : ℤ}
    (hi : i < bot v p) : lval v p < v (p.coeff i) + i :=
  lval_lt_of_notMem_lead hsep hp fun h => absurd (bot_le_of_mem h) (not_le.mpr hi)

theorem lval_lt_of_top_lt (hsep : Separated v) {p : Lau R} (hp : p ≠ 0) {i : ℤ}
    (hi : top v p < i) : lval v p < v (p.coeff i) + i :=
  lval_lt_of_notMem_lead hsep hp fun h => absurd (le_top_of_mem h) (not_le.mpr hi)

theorem bot_le_top {p : Lau R} (hp : p ≠ 0) : bot v p ≤ top v p :=
  le_top_of_mem (bot_mem_lead hp)

/-! ### `ṽ` is multiplicative -/

theorem le_lval_mul (p q : Lau R) : lval v p + lval v q ≤ lval v (p * q) := by
  refine le_lval v fun n => ?_
  rw [coeff_mul_apply_left, Finsupp.sum]
  refine wt_le_sum_add v _ _ fun h _ => ?_
  calc lval v p + lval v q ≤ (v (p.coeff h) + h) + (v (q.coeff (-h + n)) + ↑(-h + n)) :=
        add_le_add (lval_le v p h) (lval_le v q _)
    _ = v (p.coeff h * q.coeff (-h + n)) + n := by
        rw [v.map_mul, add_add_add_comm, ← WithTop.coe_add]; congr 2; ring

theorem lval_mul (hsep : Separated v) (p q : Lau R) : lval v (p * q) = lval v p + lval v q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  refine le_antisymm ?_ (le_lval_mul p q)
  set r := bot v p
  set s := bot v q
  have hr := mem_lead.mp (bot_mem_lead (v := v) hp)
  have hs := mem_lead.mp (bot_mem_lead (v := v) hq)
  have hL : lval v p + lval v q = v (p.coeff r * q.coeff s) + ↑(r + s) := by
    rw [← hr.2, ← hs.2, v.map_mul, add_add_add_comm, WithTop.coe_add]
  have hLt : lval v p + lval v q ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨lval_ne_top hsep hp, lval_ne_top hsep hq⟩
  have hrs : r ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hr.1
  have hcoeff : (p * q).coeff (r + s) = p.coeff r * q.coeff s +
      ∑ h ∈ p.coeff.support.erase r, p.coeff h * q.coeff (-h + (r + s)) := by
    rw [coeff_mul_apply_left, Finsupp.sum, ← Finset.add_sum_erase _ _ hrs]
    congr 2; ring_nf
  have hrest : lval v p + lval v q <
      v (∑ h ∈ p.coeff.support.erase r, p.coeff h * q.coeff (-h + (r + s))) + ↑(r + s) := by
    refine wt_lt_sum_add v _ _ hLt fun h hh => ?_
    have hne : h ≠ r := Finset.ne_of_mem_erase hh
    have heq : v (p.coeff h * q.coeff (-h + (r + s))) + ↑(r + s) =
        (v (p.coeff h) + h) + (v (q.coeff (-h + (r + s))) + ↑(-h + (r + s))) := by
      rw [v.map_mul, add_add_add_comm, ← WithTop.coe_add]; congr 2; ring
    rw [heq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact WithTop.add_lt_add_of_lt_of_le (lval_ne_top hsep hq)
        (lval_lt_of_lt_bot hsep hp hlt) (lval_le v q _)
    · have : -h + (r + s) < s := by omega
      exact WithTop.add_lt_add_of_le_of_lt (lval_ne_top hsep hp) (lval_le v p h)
        (lval_lt_of_lt_bot hsep hq this)
  have hlt : v (p.coeff r * q.coeff s) <
      v (∑ h ∈ p.coeff.support.erase r, p.coeff h * q.coeff (-h + (r + s))) := by
    have := hL ▸ hrest
    exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mp this
  calc lval v (p * q) ≤ v ((p * q).coeff (r + s)) + ↑(r + s) := lval_le v _ _
    _ = lval v p + lval v q := by
        rw [hcoeff, v.map_add_eq_of_lt_left hlt, hL]

theorem mul_ne_zero' (hsep : Separated v) {p q : Lau R} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 := fun h => by
  have := lval_mul hsep p q
  rw [h, lval_zero] at this
  exact WithTop.add_ne_top.mpr ⟨lval_ne_top hsep hp, lval_ne_top hsep hq⟩ this.symm

/-! ### Powers of `t` -/

/-- `tᵏ`, `k ∈ ℤ`. -/
noncomputable def tp (k : ℤ) : Lau R := single k 1

theorem tp_add (a b : ℤ) : (tp (a + b) : Lau R) = tp a * tp b := by
  simp [tp, single_mul_single]

@[simp] theorem tp_zero : (tp 0 : Lau R) = 1 := rfl

theorem tp_commute (k : ℤ) (p : Lau R) : Commute (tp k) p :=
  single_commute (fun m => AddCommute.all k m) (fun r => Commute.one_left r) p

theorem tp_mul_tp_neg (k : ℤ) : (tp k : Lau R) * tp (-k) = 1 := by
  rw [← tp_add, add_neg_cancel, tp_zero]

theorem tp_neg_mul_tp (k : ℤ) : (tp (-k) : Lau R) * tp k = 1 := by
  rw [← tp_add, neg_add_cancel, tp_zero]

theorem coeff_tp_mul (k : ℤ) (p : Lau R) (i : ℤ) : (tp k * p).coeff i = p.coeff (-k + i) := by
  simp [tp]

theorem lval_tp_mul (k : ℤ) (p : Lau R) : lval v (tp k * p) = lval v p + k := by
  classical
  -- the coefficients of `tᵏ p` are those of `p`, shifted by `k`
  apply le_antisymm
  · by_cases hp : p = 0
    · simp [hp]
    obtain ⟨i, _, hi⟩ := exists_lval_eq (v := v) hp
    calc lval v (tp k * p) ≤ v ((tp k * p).coeff (k + i)) + ↑(k + i) := lval_le v _ _
      _ = lval v p + k := by
          rw [coeff_tp_mul, hi, WithTop.coe_add]
          simp only [neg_add_cancel_left]; rw [add_assoc, add_comm (k : WithTop ℤ)]
  · refine le_lval v fun j => ?_
    rw [coeff_tp_mul]
    calc lval v p + k ≤ v (p.coeff (-k + j)) + ↑(-k + j) + k := by gcongr; exact lval_le v _ _
      _ = v (p.coeff (-k + j)) + j := by
          rw [add_assoc, ← WithTop.coe_add]; congr 2; ring

end DartLean.CohnEmbedding
