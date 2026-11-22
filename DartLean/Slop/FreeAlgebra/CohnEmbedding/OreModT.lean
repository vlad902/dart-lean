module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.LaurentVal
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Cohn's embedding theorem, part 2: the Ore condition modulo `tⁿ`

Write `B = R[t, t⁻¹]` with the valuation `ṽ = lval v` of `LaurentVal.lean`, `C = {ṽ ≥ 0}` and
`U = {ṽ = 0}`. Cohn (*Skew Fields* Lemma 2.6.3) needs `U` to be an Ore set modulo `tⁿ` for every
`n`, which he derives by induction from the case `n = 1`, i.e. from the Ore condition in
`C/tC ≅ gr R`, for **all** (not necessarily homogeneous) elements of `gr R`.

Our hypothesis `LeadingLeftOre` only gives the Ore condition for *leading forms*, i.e. homogeneous
elements of `gr R`. The passage to arbitrary elements is a Euclid-style induction on the width
`top − bot` of the set of leading indices (`oreRel_step`): cancel the top leading term of the
wider element against the top leading term of the other one; the remainder has strictly smaller
width. This replaces the (unproved in the book) identification of `C/tC` with a right Ore
domain.

Everything here is left-handed (`p * x ≈ q * u`), matching Mathlib's `OreLocalization`.
-/

namespace DartLean.CohnEmbedding

universe u

open AddMonoidAlgebra

variable {R : Type u} [Ring R] {v : AddValuation R (WithTop ℤ)}

theorem lval_eq_of_lt_sub {a b : Lau R} (h : lval v a < lval v (a - b)) :
    lval v b = lval v a := by
  have h1 := min_le_lval_sub v a (a - b)
  rw [sub_sub_cancel] at h1
  have h2 := min_le_lval_add v b (a - b)
  rw [add_sub_cancel] at h2
  refine le_antisymm ?_ ?_
  · by_contra hc
    replace hc := not_le.mp hc
    exact absurd h2 (not_le.mpr (lt_min hc h))
  · rwa [min_eq_left h.le] at h1

theorem wt_add_one_le_of_lt {a b : WithTop ℤ} (h : a < b) : a + 1 ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (not_lt.mpr le_top)
    | coe a =>
      have : a < b := WithTop.coe_lt_coe.mp h
      exact_mod_cast (show a + 1 ≤ b by omega)

@[simp] theorem lval_one : lval v (1 : Lau R) = 0 := by
  rw [one_def, lval_single, AddValuation.map_one]; simp

/-- `P(x, u)`: some nonzero left multiple of `x` has the same leading form as a left multiple
of `u`. -/
def OreRel (v : AddValuation R (WithTop ℤ)) (x u : Lau R) : Prop :=
  ∃ p q : Lau R, p ≠ 0 ∧ lval v (p * x) < lval v (p * x - q * u)

theorem OreRel.symm {x u : Lau R} (h : OreRel v x u) : OreRel v u x := by
  obtain ⟨p, q, hp, hlt⟩ := h
  have heq := lval_eq_of_lt_sub hlt
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hlt
  refine ⟨q, p, hq, ?_⟩
  rw [heq, lval_sub_comm]
  exact hlt

/-- One Euclid step: cancel the top leading term of the wider element. -/
theorem oreRel_step (hsep : Separated v) (hOre : LeadingLeftOre v) {x u : Lau R}
    (hx : x ≠ 0) (hu : u ≠ 0) (hspan : top v u - bot v u ≤ top v x - bot v x)
    (ih : ∀ x₁ : Lau R, x₁ ≠ 0 → top v x₁ - bot v x₁ < top v x - bot v x → OreRel v x₁ u) :
    OreRel v x u := by
  have hxl := mem_lead.mp (top_mem_lead (v := v) hx)
  have hul := mem_lead.mp (top_mem_lead (v := v) hu)
  obtain ⟨r, s, hr, hs, hrs⟩ := hOre _ _ hxl.1 hul.1
  set a := x.coeff (top v x) with ha
  set b := u.coeff (top v u) with hb
  set β := top v x - top v u with hβ
  set h : Lau R := single 0 r with hh
  set h' : Lau R := single β s with hh'
  set x₁ := h * x - h' * u with hx₁def
  have hvr := val_ne_top hsep hr
  have hvs := val_ne_top hsep hs
  have hh0 : h ≠ 0 := by rw [hh, Ne, single_eq_zero]; exact hr
  have hab : v (s * b) = v (r * a) := by
    rw [v.map_sub_swap] at hrs
    exact v.map_eq_of_lt_sub hrs
  set m := v r + lval v x with hmdef
  have hm : lval v (h * x) = m := by
    rw [lval_mul hsep, hh, lval_single]; simp [hmdef]
  have hm'' : lval v (h' * u) = v s + ↑β + lval v u := by
    rw [lval_mul hsep, hh', lval_single]
  have hm' : v s + ↑β + lval v u = m := by
    have e1 : v r + v a = v s + v b := by rw [← v.map_mul, ← v.map_mul, hab]
    have e2 : ((top v x : ℤ) : WithTop ℤ) = (β : WithTop ℤ) + (top v u : WithTop ℤ) := by
      rw [← WithTop.coe_add]; congr 1; omega
    rw [hmdef, ← hxl.2, ← hul.2]
    calc v s + ↑β + (v b + ↑(top v u)) = (v s + v b) + (↑β + ↑(top v u)) := by ac_rfl
      _ = (v r + v a) + ↑(top v x) := by rw [e1, e2]
      _ = v r + (v a + ↑(top v x)) := by ac_rfl
  have hcx : ∀ i, (h * x).coeff i = r * x.coeff i := fun i => by
    rw [hh, coeff_single_mul_apply, neg_zero, zero_add]
  have hcu : ∀ i, (h' * u).coeff i = s * u.coeff (-β + i) := fun i => by
    rw [hh', coeff_single_mul_apply]
  have hmtop : m ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hvr, lval_ne_top hsep hx⟩
  have hmx1 : m ≤ lval v x₁ := by
    have := min_le_lval_sub v (h * x) (h' * u)
    rwa [hm, hm'', hm', min_self] at this
  by_cases hdone : m < lval v x₁
  · exact ⟨h, h', hh0, by rwa [hm]⟩
  have hx₁m : lval v x₁ = m := le_antisymm (not_lt.mp hdone) hmx1
  have hx₁ : x₁ ≠ 0 := by
    intro h0
    rw [h0, lval_zero] at hx₁m
    exact hmtop hx₁m.symm
  have hkey : ∀ i, (i < bot v x ∨ top v x ≤ i) → m < v (x₁.coeff i) + i := by
    intro i hi
    have hc : x₁.coeff i = r * x.coeff i - s * u.coeff (-β + i) := by
      rw [hx₁def, coeff_sub, Finsupp.sub_apply, hcx, hcu]
    rcases eq_or_ne i (top v x) with rfl | hne
    · have e : -β + top v x = top v u := by omega
      rw [hc, e]
      have hm_eq : m = v (r * a) + ↑(top v x) := by rw [v.map_mul, add_assoc, hxl.2]
      rw [hm_eq]
      exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mpr hrs
    · have h1 : m < v (r * x.coeff i) + i := by
        have : lval v x < v (x.coeff i) + i := by
          rcases hi with hi | hi
          · exact lval_lt_of_lt_bot hsep hx hi
          · exact lval_lt_of_top_lt hsep hx (lt_of_le_of_ne hi (Ne.symm hne))
        calc m < v r + (v (x.coeff i) + i) := WithTop.add_lt_add_left hvr this
          _ = v (r * x.coeff i) + i := by rw [v.map_mul, add_assoc]
      have h2 : m < v (s * u.coeff (-β + i)) + i := by
        have : lval v u < v (u.coeff (-β + i)) + ↑(-β + i) := by
          rcases hi with hi | hi
          · exact lval_lt_of_lt_bot hsep hu (by omega)
          · exact lval_lt_of_top_lt hsep hu (by omega)
        calc m = v s + ↑β + lval v u := hm'.symm
          _ < v s + ↑β + (v (u.coeff (-β + i)) + ↑(-β + i)) :=
              WithTop.add_lt_add_left (add_coe_ne_top hvs β) this
          _ = v (s * u.coeff (-β + i)) + (↑β + ↑(-β + i)) := by rw [v.map_mul]; ac_rfl
          _ = v (s * u.coeff (-β + i)) + i := by rw [← WithTop.coe_add]; congr 2; ring
      rw [hc]
      calc m < min (v (r * x.coeff i) + i) (v (s * u.coeff (-β + i)) + i) := lt_min h1 h2
        _ = min (v (r * x.coeff i)) (v (s * u.coeff (-β + i))) + i := min_add_add_right _ _ _
        _ ≤ v (r * x.coeff i - s * u.coeff (-β + i)) + i := by gcongr; exact v.map_sub _ _
  have htop : top v x₁ < top v x := by
    by_contra hc
    replace hc := not_lt.mp hc
    have hl := mem_lead.mp (top_mem_lead (v := v) hx₁)
    have := hkey _ (Or.inr hc)
    rw [hl.2, hx₁m] at this
    exact lt_irrefl _ this
  have hbot : bot v x ≤ bot v x₁ := by
    by_contra hc
    replace hc := not_le.mp hc
    have hl := mem_lead.mp (bot_mem_lead (v := v) hx₁)
    have := hkey _ (Or.inl hc)
    rw [hl.2, hx₁m] at this
    exact lt_irrefl _ this
  obtain ⟨p₁, q₁, hp₁, hlt₁⟩ := ih x₁ hx₁ (by omega)
  refine ⟨p₁ * h, p₁ * h' + q₁, mul_ne_zero' hsep hp₁ hh0, ?_⟩
  have e : p₁ * h * x - (p₁ * h' + q₁) * u = p₁ * x₁ - q₁ * u := by
    rw [hx₁def]; noncomm_ring
  have e2 : lval v (p₁ * h * x) = lval v (p₁ * x₁) := by
    rw [mul_assoc, lval_mul hsep p₁ (h * x), hm, lval_mul hsep p₁ x₁, hx₁m]
  rw [e, e2]
  exact hlt₁

/-- The Ore condition for arbitrary nonzero elements of `B` (modulo higher terms). -/
theorem oreRel (hsep : Separated v) (hOre : LeadingLeftOre v) :
    ∀ n : ℕ, ∀ x u : Lau R, x ≠ 0 → u ≠ 0 →
      (top v x - bot v x).toNat + (top v u - bot v u).toNat = n → OreRel v x u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x u hx hu hn
  have bx := bot_le_top (v := v) hx
  have bu := bot_le_top (v := v) hu
  by_cases hs : top v u - bot v u ≤ top v x - bot v x
  · refine oreRel_step hsep hOre hx hu hs fun x₁ hx₁ hlt => ih _ ?_ x₁ u hx₁ hu rfl
    have := bot_le_top (v := v) hx₁
    omega
  · refine OreRel.symm (oreRel_step hsep hOre hu hx (by omega) fun u₁ hu₁ hlt =>
      ih _ ?_ u₁ x hu₁ hx rfl)
    have := bot_le_top (v := v) hu₁
    omega

theorem lval_tp_mul_sub (k : ℤ) (a b : Lau R) :
    tp k * a - tp k * b = tp k * (a - b) := (mul_sub _ _ _).symm

/-- The one-step Ore condition against an element `u` with `ṽ u = 0`. -/
theorem ore_base (hsep : Separated v) (hOre : LeadingLeftOre v) (x u : Lau R)
    (hu : lval v u = 0) :
    ∃ p q : Lau R, lval v p = 0 ∧ lval v x ≤ lval v q ∧
      lval v x + 1 ≤ lval v (p * x - q * u) := by
  by_cases hx : x = 0
  · exact ⟨1, 0, lval_one, by simp [hx], by simp [hx]⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨p, q, hp, hlt⟩ := oreRel hsep hOre _ x u hx hu0 rfl
  obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp (lval_ne_top hsep hp)
  have heq := lval_eq_of_lt_sub hlt
  rw [lval_mul hsep, lval_mul hsep, hu, add_zero] at heq
  refine ⟨tp (-K) * p, tp (-K) * q, ?_, ?_, ?_⟩
  · rw [lval_tp_mul, ← hK, ← WithTop.coe_add, add_neg_cancel]; rfl
  · rw [lval_tp_mul, heq, ← hK]
    calc lval v x = lval v x + ↑(K + -K) := by rw [add_neg_cancel]; simp
      _ = ↑K + lval v x + ↑(-K) := by rw [WithTop.coe_add]; ac_rfl
      _ ≤ _ := le_rfl
  · rw [mul_assoc, mul_assoc, lval_tp_mul_sub, lval_tp_mul]
    have h2 : lval v (p * x) = ↑K + lval v x := by rw [lval_mul hsep, ← hK]
    rw [h2] at hlt
    have h3 := wt_add_one_le_of_lt hlt
    calc lval v x + 1 = (↑K + lval v x + 1) + ↑(-K) := by
          rw [show ((↑K + lval v x + 1) + ↑(-K) : WithTop ℤ) =
            lval v x + 1 + (↑K + ↑(-K)) by ac_rfl, ← WithTop.coe_add, add_neg_cancel]; simp
      _ ≤ lval v (p * x - q * u) + ↑(-K) := by gcongr

/-- `U` is an Ore set modulo `tⁿ`, lifted to `B`: for `x ∈ C` and `u ∈ U` there are `p ∈ U`,
`q ∈ C` with `ṽ(p x − q u) ≥ n` (Cohn, *Skew Fields* Lemma 2.6.3). -/
theorem ore_level (hsep : Separated v) (hOre : LeadingLeftOre v) (n : ℕ) (x u : Lau R)
    (hx : 0 ≤ lval v x) (hu : lval v u = 0) :
    ∃ p q : Lau R, lval v p = 0 ∧ 0 ≤ lval v q ∧ (n : WithTop ℤ) ≤ lval v (p * x - q * u) := by
  induction n with
  | zero => exact ⟨1, 0, lval_one, by simp, by simpa using hx⟩
  | succ n ih =>
    obtain ⟨p, q, hp, hq, hz⟩ := ih
    set z := p * x - q * u with hzdef
    have hz0 : (0 : WithTop ℤ) ≤ lval v z := le_trans (by exact_mod_cast Nat.zero_le n) hz
    obtain ⟨p₁, q₁, hp₁, hq₁, hz₁⟩ := ore_base hsep hOre z u hu
    refine ⟨p₁ * p, p₁ * q + q₁, ?_, ?_, ?_⟩
    · rw [lval_mul hsep, hp₁, hp, add_zero]
    · refine le_trans (le_min ?_ (hz0.trans hq₁)) (min_le_lval_add v _ _)
      rw [lval_mul hsep, hp₁, zero_add]; exact hq
    · have e : p₁ * p * x - (p₁ * q + q₁) * u = p₁ * z - q₁ * u := by
        rw [hzdef]; noncomm_ring
      rw [e]
      calc ((n + 1 : ℕ) : WithTop ℤ) = (n : WithTop ℤ) + 1 := by push_cast; rfl
        _ ≤ lval v z + 1 := by gcongr
        _ ≤ _ := hz₁

end DartLean.CohnEmbedding
