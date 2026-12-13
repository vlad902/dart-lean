module

public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! # Serial rings are Ore rings (Gregul–Kirichenko; Tuganbaev 11.70)

A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer (1998), Proposition 11.70(2)
(credited to O. E. Gregul and V. V. Kirichenko, *On semihereditary serial rings*, Ukr. Mat. Zh.
39 (1987) 156–161): a (two-sided) serial ring has a classical ring of quotients, i.e. its regular
elements form a left and a right Ore set.

Everything is elementwise, for a complete family `e : ι → A` of orthogonal idempotents with
every `eᵢ A` and `A eᵢ` uniserial (`Fam e`, the hypotheses `NoethSerial.RU`/`CU` without
Noetherianity).  Writing `aᵢⱼ = eᵢ a eⱼ` for the Peirce entries:

* `GL`/`GR` — `x ∈ eᵢ A eⱼ` is left-cancellable on `eⱼ A` / right-cancellable on `A eᵢ`
  ("`x ∈ Tᵢⱼ`" in Tuganbaev 11.67); `good_of_mul` is 11.67(2) and `good_mul` its converse.
* `mem_nonZeroDivisors_sum` — a diagonal element with good entries is regular.
* `exists_diag_mul_eq` — Tuganbaev 11.70(1): the diagonal good elements form a right Ore set.
* `exists_pmono` — Tuganbaev 11.53(2)(i): every element is equivalent, under multiplication by
  units on both sides, to a "monomial" one (at most one nonzero entry in every row and column).
  The induction removes one row at a time; see the docstring of `exists_pmono`.
* `exists_pow_diag` — 11.55(1): some power of a monomial element is diagonal.
* `exists_mul_eq_of_mem_nonZeroDivisors` — 11.70(2): the right Ore condition for the regular
  elements; `P_94_left_right_of_fam` packages both sides.
-/

namespace DartLean

universe u

namespace SerialOre

open NoethSerial MulOpposite

variable {A : Type u} [Ring A] {ι : Type*} [Fintype ι]

/-- A complete family of orthogonal idempotents with every `eᵢ A` and `A eᵢ` uniserial. -/
structure Fam (e : ι → A) : Prop where
  coi : CompleteOrthogonalIdempotents e
  ru : ∀ i, RU (e i)
  cu : ∀ i, CU (e i)

/-- `x` is left-cancellable on `e j A`. -/
def GL (e : ι → A) (j : ι) (x : A) : Prop := ∀ b, e j * b = b → x * b = 0 → b = 0

/-- `x` is right-cancellable on `A e i`. -/
def GR (e : ι → A) (i : ι) (x : A) : Prop := ∀ c, c * e i = c → c * x = 0 → c = 0

/-- The complete orthogonal idempotents used in a Peirce decomposition. -/
structure Frame (e : ι → A) : Prop where
  coi : CompleteOrthogonalIdempotents e

theorem Fam.frame {e : ι → A} (h : Fam e) : Frame e := ⟨h.coi⟩

/-- Entries in distinct columns of a row have comparable principal right ideals. -/
def RowComparable (e : ι → A) : Prop :=
  ∀ i j k, j ≠ k → ∀ x y, e i * x = x → e i * y = y →
    x * e j = x → y * e k = y → (∃ r, x = y * r) ∨ ∃ r, y = x * r

theorem Fam.rowComparable {e : ι → A} (h : Fam e) : RowComparable e :=
  fun i _ _ _ x y hx hy _ _ => h.ru i x y hx hy

section Basic

variable {e : ι → A} (h : Frame e)
include h

theorem Frame.idem (i : ι) : e i * e i = e i := (h.coi.idem i).eq

theorem Frame.ortho {i j : ι} (hij : i ≠ j) : e i * e j = 0 := h.coi.ortho hij

theorem Frame.sum_eq : ∑ i, e i = 1 := h.coi.complete

theorem Frame.sum_mul_eq (x : A) : ∑ i, e i * x = x := by
  rw [← Finset.sum_mul, h.sum_eq, one_mul]

theorem Frame.mul_sum_eq (x : A) : ∑ i, x * e i = x := by
  rw [← Finset.mul_sum, h.sum_eq, mul_one]

/-- A row of `x` is the sum of its entries. -/
theorem Frame.row_eq (x : A) (i : ι) : e i * x = ∑ j, e i * x * e j := by
  rw [← Finset.mul_sum, h.sum_eq, mul_one]

/-- A column of `x` is the sum of its entries. -/
theorem Frame.col_eq (x : A) (j : ι) : x * e j = ∑ i, e i * x * e j := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, h.sum_eq, one_mul]

theorem Frame.eq_zero_of_ent (x : A) (hx : ∀ i j, e i * x * e j = 0) : x = 0 := by
  rw [← h.sum_mul_eq x]
  exact Finset.sum_eq_zero fun i _ => by
    rw [h.row_eq]; exact Finset.sum_eq_zero fun j _ => hx i j

/-- Entries of a product. -/
theorem Frame.ent_mul (x y : A) (i j : ι) :
    e i * (x * y) * e j = ∑ k, (e i * x * e k) * (e k * y * e j) := by
  have : x * y = ∑ k, x * e k * (e k * y) := by
    simp_rw [mul_assoc, ← mul_assoc (e _) (e _), h.idem, ← mul_assoc, ← Finset.sum_mul,
      h.mul_sum_eq]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc]

/-- A diagonal element is the sum of its diagonal entries. -/
theorem Frame.eq_sum_diag (x : A) (hx : ∀ i j, i ≠ j → e i * x * e j = 0) :
    x = ∑ i, e i * x * e i := by
  conv_lhs => rw [← h.sum_mul_eq x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.row_eq, Finset.sum_eq_single i (fun j _ hji => hx i j (Ne.symm hji)) (by simp)]
  rw [mul_assoc (e i * x), h.idem]

end Basic

section

variable {e : ι → A} (h : Fam e)

include h

theorem Fam.idem (i : ι) : e i * e i = e i := h.frame.idem i

theorem Fam.ortho {i j : ι} (hij : i ≠ j) : e i * e j = 0 := h.frame.ortho hij

theorem Fam.sum_eq : ∑ i, e i = 1 := h.frame.sum_eq

theorem Fam.sum_mul_eq (x : A) : ∑ i, e i * x = x := h.frame.sum_mul_eq x

theorem Fam.mul_sum_eq (x : A) : ∑ i, x * e i = x := h.frame.mul_sum_eq x

theorem Fam.row_eq (x : A) (i : ι) : e i * x = ∑ j, e i * x * e j := h.frame.row_eq x i

theorem Fam.col_eq (x : A) (j : ι) : x * e j = ∑ i, e i * x * e j := h.frame.col_eq x j

theorem Fam.eq_zero_of_ent (x : A) (hx : ∀ i j, e i * x * e j = 0) : x = 0 :=
  h.frame.eq_zero_of_ent x hx

theorem Fam.ent_mul (x y : A) (i j : ι) :
    e i * (x * y) * e j = ∑ k, (e i * x * e k) * (e k * y * e j) := h.frame.ent_mul x y i j

theorem Fam.eq_sum_diag (x : A) (hx : ∀ i j, i ≠ j → e i * x * e j = 0) :
    x = ∑ i, e i * x * e i := h.frame.eq_sum_diag x hx

end

/-- `1 - N` is a unit when `N² = 0`. -/
theorem isUnit_one_sub {N : A} (hN : N * N = 0) : IsUnit (1 - N) :=
  ⟨⟨1 - N, 1 + N, by rw [sub_mul, mul_add, mul_add, hN, one_mul, mul_one, one_mul]; abel,
    by rw [add_mul, mul_sub, mul_sub, hN, one_mul, mul_one, one_mul]; abel⟩, rfl⟩

section Good

variable {e : ι → A} (h : Fam e)
include h

/-- **Tuganbaev 11.67(2).**  If `v ∈ eᵢAeⱼ`, `w ∈ eⱼAeᵢ` and `vw` is good in `eᵢAeᵢ`, then `v`
and `w` are good. -/
theorem good_of_mul {i j : ι} {v w : A} (hv1 : e i * v = v) (hv2 : v * e j = v)
    (hw1 : e j * w = w) (hw2 : w * e i = w) (hv0 : v ≠ 0)
    (hL : GL e i (v * w)) (hR : GR e i (v * w)) :
    GL e j v ∧ GR e i v ∧ GL e i w ∧ GR e j w := by
  have hei : e i ≠ 0 := fun h0 => hv0 (by rw [← hv1, h0, zero_mul])
  have hvw0 : v * w ≠ 0 := fun h0 =>
    hei (hR (e i) (h.idem i) (by rw [← mul_assoc, hv1, h0]))
  refine ⟨fun b hb hvb => ?_, fun c hc hcv => hR c hc (by rw [← mul_assoc, hcv, zero_mul]),
    fun b hb hwb => hL b hb (by rw [mul_assoc, hwb, mul_zero]), fun c hc hcw => ?_⟩
  · rcases h.ru j b w hb hw1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr' : e i * r = 0 := hL (e i * r) (by rw [← mul_assoc, h.idem])
        (by rw [mul_assoc, ← mul_assoc w, hw2, ← hr, hvb])
      rw [hr, ← hw2, mul_assoc, hr', mul_zero]
    · exact absurd (by rw [hr, ← mul_assoc, hvb, zero_mul]) hvw0
  · rcases h.cu j c v hc hv2 with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr' : r * e i = 0 := hR (r * e i) (by rw [mul_assoc, h.idem])
        (by rw [← mul_assoc, mul_assoc r, hv1, ← hr, hcw])
      rw [hr, ← hv1, ← mul_assoc, hr', zero_mul]
    · exact absurd (by rw [hr, mul_assoc, hcw, mul_zero]) hvw0

omit h [Fintype ι] in
/-- Products of good elements are good. -/
theorem good_mul {i j k : ι} {x y : A} (hx2 : x * e j = x) (hy1 : e j * y = y)
    (hxL : GL e j x) (hxR : GR e i x) (hyL : GL e k y) (hyR : GR e j y) :
    GL e k (x * y) ∧ GR e i (x * y) :=
  ⟨fun b hb hxyb => hyL b hb (hxL (y * b) (by rw [← mul_assoc, hy1])
      (by rw [← mul_assoc, hxyb])),
    fun c hc hcxy => hxR c hc (hyR (c * x) (by rw [mul_assoc, hx2])
      (by rw [mul_assoc, hcxy]))⟩

omit h [Fintype ι] in
theorem good_e (i : ι) : GL e i (e i) ∧ GR e i (e i) :=
  ⟨fun _ hb h0 => hb ▸ h0, fun _ hc h0 => hc ▸ h0⟩

omit h in
/-- A diagonal element with good diagonal entries is regular. -/
theorem Frame.mem_nonZeroDivisors_sum (h : Frame e) (t : ι → A) (ht1 : ∀ i, e i * t i = t i)
    (ht2 : ∀ i, t i * e i = t i) (hg : ∀ i, GL e i (t i) ∧ GR e i (t i)) :
    ∑ i, t i ∈ nonZeroDivisors A := by
  have hrow : ∀ i, e i * ∑ k, t k = t i := fun i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun k _ hki => by
      rw [← ht1 k, ← mul_assoc, h.ortho (Ne.symm hki), zero_mul]) (by simp), ht1]
  have hcol : ∀ i, (∑ k, t k) * e i = t i := fun i => by
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun k _ hki => by
      rw [← ht2 k, mul_assoc, h.ortho hki, mul_zero]) (by simp), ht2]
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← h.sum_mul_eq x]
    refine Finset.sum_eq_zero fun i _ => (hg i).1 _ (by rw [← mul_assoc, h.idem]) ?_
    rw [← mul_assoc, ht2, ← hrow, mul_assoc, hx, mul_zero]
  · rw [← h.mul_sum_eq x]
    refine Finset.sum_eq_zero fun i _ => (hg i).2 _ (by rw [mul_assoc, h.idem]) ?_
    rw [mul_assoc, ht1, ← hcol, ← mul_assoc, hx, zero_mul]

omit h in
/-- The diagonal entries of a regular diagonal element are good. -/
theorem Frame.good_of_diag (h : Frame e) {s : A} (hs : s ∈ nonZeroDivisors A)
    (hd : ∀ i j, i ≠ j → e i * s * e j = 0) (i : ι) :
    GL e i (e i * s * e i) ∧ GR e i (e i * s * e i) := by
  rw [mem_nonZeroDivisors_iff] at hs
  refine ⟨fun b hb hsb => hs.1 b ?_, fun c hc hcs => hs.2 c ?_⟩
  · rw [← h.sum_mul_eq (s * b)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : e k * (s * b) = e k * s * e i * b := by rw [mul_assoc (e k * s), hb, mul_assoc]
    rw [this]
    by_cases hki : k = i
    · subst hki; exact hsb
    · rw [hd k i hki, zero_mul]
  · rw [← h.mul_sum_eq (c * s)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : c * s * e k = c * (e i * s * e k) := by
      rw [← hc]; simp only [mul_assoc]; rw [← mul_assoc (e i) (e i), h.idem]
    rw [this]
    by_cases hki : i = k
    · subst hki; exact hcs
    · rw [hd i k hki, mul_zero]

theorem mem_nonZeroDivisors_sum (t : ι → A) (ht1 : ∀ i, e i * t i = t i)
    (ht2 : ∀ i, t i * e i = t i) (hg : ∀ i, GL e i (t i) ∧ GR e i (t i)) :
    ∑ i, t i ∈ nonZeroDivisors A := h.frame.mem_nonZeroDivisors_sum t ht1 ht2 hg

theorem good_of_diag {s : A} (hs : s ∈ nonZeroDivisors A)
    (hd : ∀ i j, i ≠ j → e i * s * e j = 0) (i : ι) :
    GL e i (e i * s * e i) ∧ GR e i (e i * s * e i) := h.frame.good_of_diag hs hd i

omit h [Fintype ι] in
/-- In a finite family of comparable principal right ideals there is a smallest one. -/
theorem exists_min_of_comparable [Finite ι] [Nonempty ι] (y : ι → A)
    (hc : ∀ i k, (∃ r, y i = y k * r) ∨ (∃ r, y k = y i * r)) :
    ∃ i₀, ∀ i, ∃ s, y i₀ = y i * s := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, S.Nonempty → ∃ i₀ ∈ S, ∀ i ∈ S, ∃ s, y i₀ = y i * s by
    obtain ⟨i₀, -, hi₀⟩ := this Finset.univ Finset.univ_nonempty
    exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a S _ ih =>
    intro _
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨a, by simp, fun i hi => ⟨1, ?_⟩⟩
      obtain rfl : i = a := by simpa using hi
      rw [mul_one]
    obtain ⟨i₀, hi₀S, hi₀⟩ := ih hS
    rcases hc i₀ a with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨i₀, Finset.mem_insert_of_mem hi₀S, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨r, hr⟩
      · exact hi₀ i hi
    · refine ⟨a, Finset.mem_insert_self a S, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨1, (mul_one _).symm⟩
      · obtain ⟨s, hs⟩ := hi₀ i hi
        exact ⟨s * r, by rw [hr, hs, mul_assoc]⟩

omit h in
/-- **Tuganbaev 11.70(1).**  Diagonal elements with good entries form a right Ore set: for such
`t = ∑ tᵢ` and any `a` there is such a `u = ∑ uⱼ` with `a u ∈ t A`. -/
theorem Frame.exists_diag_mul_eq (h : Frame e) (hru : ∀ i, RU (e i))
    (hfactor : ∀ {i j : ι} {v w : A}, e i * v = v → v * e j = v →
      e j * w = w → w * e i = w → v ≠ 0 → GL e i (v * w) → GR e i (v * w) →
      GL e j v ∧ GR e i v ∧ GL e i w ∧ GR e j w)
    (t : ι → A) (ht1 : ∀ i, e i * t i = t i)
    (ht2 : ∀ i, t i * e i = t i) (hg : ∀ i, GL e i (t i) ∧ GR e i (t i)) (a : A) :
    ∃ u : ι → A, (∀ j, e j * u j = u j) ∧ (∀ j, u j * e j = u j) ∧
      (∀ j, GL e j (u j) ∧ GR e j (u j)) ∧ ∃ z, a * ∑ j, u j = (∑ i, t i) * z := by
  classical
  have step : ∀ i j, ∃ w, e j * w = w ∧ w * e j = w ∧ (GL e j w ∧ GR e j w) ∧
      ∃ z, e i * a * e j * w = t i * z := by
    intro i j
    set x := e i * a * e j with hx
    have hx1 : e i * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, h.idem]
    have hx2 : x * e j = x := by rw [hx, mul_assoc, h.idem]
    have case1 : (∃ r, x = t i * r) → ∃ w, e j * w = w ∧ w * e j = w ∧ (GL e j w ∧ GR e j w) ∧
        ∃ z, x * w = t i * z := fun ⟨r, hr⟩ =>
      ⟨e j, h.idem j, h.idem j, good_e j, r, by rw [hx2, hr]⟩
    by_cases hx0 : x = 0
    · exact case1 ⟨0, by rw [hx0, mul_zero]⟩
    rcases hru i x (t i) hx1 (ht1 i) with hr | ⟨r, hr⟩
    · exact case1 hr
    set b := e j * r * e i with hb
    have htb : t i = x * b := by
      rw [hb, ← mul_assoc, ← mul_assoc, hx2, ← hr, ht2]
    have hb1 : e j * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, h.idem]
    have hb2 : b * e i = b := by rw [hb, mul_assoc, h.idem]
    obtain ⟨hxL, hxR, hbL, hbR⟩ := hfactor hx1 hx2 hb1 hb2 hx0
      (htb ▸ (hg i).1) (htb ▸ (hg i).2)
    refine ⟨b * x, by rw [← mul_assoc, hb1], by rw [mul_assoc, hx2],
      good_mul hb2 hx1 hbL hbR hxL hxR, x, by rw [← mul_assoc, ← htb]⟩
  choose w hw1 hw2 hwg z hz using step
  have hmin : ∀ j, ∃ i₀, ∀ i, ∃ s, w i₀ j = w i j * s := fun j => by
    have : Nonempty ι := ⟨j⟩
    exact exists_min_of_comparable (fun i => w i j) fun i k => hru j _ _ (hw1 i j) (hw1 k j)
  choose i₀ s hs using hmin
  refine ⟨fun j => w (i₀ j) j, fun j => hw1 _ j, fun j => hw2 _ j, fun j => hwg _ j,
    ∑ j, ∑ i, e i * z i j * s j i, ?_⟩
  have hcol : ∀ i, (∑ k, t k) * e i = t i := fun i => by
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun k _ hki => by
      rw [← ht2 k, mul_assoc, h.ortho hki, mul_zero]) (by simp), ht2]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hw1 (i₀ j) j, ← mul_assoc, h.col_eq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs j i, ← mul_assoc, hz, ← hcol]
  simp only [mul_assoc]

theorem exists_diag_mul_eq (t : ι → A) (ht1 : ∀ i, e i * t i = t i)
    (ht2 : ∀ i, t i * e i = t i) (hg : ∀ i, GL e i (t i) ∧ GR e i (t i)) (a : A) :
    ∃ u : ι → A, (∀ j, e j * u j = u j) ∧ (∀ j, u j * e j = u j) ∧
      (∀ j, GL e j (u j) ∧ GR e j (u j)) ∧ ∃ z, a * ∑ j, u j = (∑ i, t i) * z :=
  h.frame.exists_diag_mul_eq h.ru (good_of_mul h) t ht1 ht2 hg a

end Good

/-! ### Monomial reduction (Tuganbaev 11.53(2)) -/

section Mono

/-- All nonzero entries of `x` lie in rows `S` and columns `T`. -/
def Supp (e : ι → A) (S T : Finset ι) (x : A) : Prop :=
  ∀ i j, e i * x * e j ≠ 0 → i ∈ S ∧ j ∈ T

/-- `U` is a unit acting as the identity on the rows and columns outside `S`. -/
def Fix (e : ι → A) (S : Finset ι) (U : A) : Prop :=
  IsUnit U ∧ ∀ i, i ∉ S → e i * U = e i ∧ U * e i = e i

/-- `x` is monomial: every row and every column has at most one nonzero entry. -/
def PMono (e : ι → A) (x : A) : Prop :=
  (∀ i j j', e i * x * e j ≠ 0 → e i * x * e j' ≠ 0 → j = j') ∧
    (∀ i i' j, e i * x * e j ≠ 0 → e i' * x * e j ≠ 0 → i = i')

variable {e : ι → A}

omit [Fintype ι] in
theorem fix_one (S : Finset ι) : Fix e S 1 := ⟨isUnit_one, fun i _ => by simp⟩

omit [Fintype ι] in
theorem Fix.mul {S : Finset ι} {U U' : A} (hU : Fix e S U) (hU' : Fix e S U') :
    Fix e S (U * U') :=
  ⟨hU.1.mul hU'.1, fun i hi => ⟨by rw [← mul_assoc, (hU.2 i hi).1, (hU'.2 i hi).1],
    by rw [mul_assoc, (hU'.2 i hi).2, (hU.2 i hi).2]⟩⟩

omit [Fintype ι] in
theorem Fix.mono {S S' : Finset ι} (hSS' : S ⊆ S') {U : A} (hU : Fix e S U) : Fix e S' U :=
  ⟨hU.1, fun i hi => hU.2 i fun h => hi (hSS' h)⟩

omit [Fintype ι] in
theorem fix_one_sub {S : Finset ι} {N : A} (hN : N * N = 0)
    (hS : ∀ i, i ∉ S → e i * N = 0 ∧ N * e i = 0) : Fix e S (1 - N) :=
  ⟨isUnit_one_sub hN, fun i hi => ⟨by rw [mul_sub, mul_one, (hS i hi).1, sub_zero],
    by rw [sub_mul, one_mul, (hS i hi).2, sub_zero]⟩⟩

variable (h : Frame e)
include h

theorem Supp.row_eq_zero {S T : Finset ι} {x : A} (hx : Supp e S T x) {i : ι} (hi : i ∉ S) :
    e i * x = 0 := by
  rw [h.row_eq]
  exact Finset.sum_eq_zero fun j _ => by_contra fun h0 => hi (hx i j h0).1

theorem Supp.col_eq_zero {S T : Finset ι} {x : A} (hx : Supp e S T x) {j : ι} (hj : j ∉ T) :
    x * e j = 0 := by
  rw [h.col_eq]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h0 => hj (hx i j h0).2

theorem Supp.fix_mul {S T : Finset ι} {x U V : A} (hx : Supp e S T x) (hU : Fix e S U)
    (hV : Fix e T V) : Supp e S T (U * x * V) := by
  intro i j hij
  refine ⟨by_contra fun hi => hij ?_, by_contra fun hj => hij ?_⟩
  · rw [← mul_assoc, ← mul_assoc, (hU.2 i hi).1, hx.row_eq_zero h hi, zero_mul, zero_mul]
  · rw [mul_assoc, mul_assoc (U * x), (hV.2 j hj).2, mul_assoc U, hx.col_eq_zero h hj,
      mul_zero, mul_zero]

theorem supp_empty {T : Finset ι} {x : A} (hx : Supp e ∅ T x) : x = 0 :=
  h.eq_zero_of_ent x fun i j => by_contra fun h0 => by simpa using (hx i j h0).1

/-- In a monomial element, a row with a nonzero entry at `l` equals that entry. -/
theorem PMono.row_eq {x : A} (hx : PMono e x) {k l : ι} (hkl : e k * x * e l ≠ 0) :
    e k * x = e k * x * e l := by
  rw [h.row_eq, Finset.sum_eq_single l (fun j _ hjl => by_contra fun h0 =>
    hjl (hx.1 k j l h0 hkl)) (by simp), mul_assoc _ (e l), h.idem]

/-- Adding a single entry at `(i₁, l)` to a monomial element supported away from row `i₁` and
column `l` keeps it monomial. -/
theorem pmono_add_single {S T : Finset ι} {D p : A} (hD : PMono e D) (hDs : Supp e S T D)
    {i₁ l : ι} (hi₁ : i₁ ∉ S) (hl : l ∉ T) (hp : e i₁ * p * e l = p) : PMono e (p + D) := by
  classical
  have hent : ∀ i j, e i * (p + D) * e j =
      (if i = i₁ ∧ j = l then p else 0) + e i * D * e j := by
    intro i j
    rw [mul_add, add_mul]
    congr 1
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      rw [← hp]; simp only [← mul_assoc, h.idem]; rw [mul_assoc _ (e j) (e j), h.idem]
    · rw [← hp]
      by_cases hi : i = i₁
      · subst hi
        have hj : j ≠ l := fun hj => hij ⟨rfl, hj⟩
        rw [mul_assoc, mul_assoc (e i * p), h.ortho (Ne.symm hj), mul_zero, mul_zero]
      · rw [← mul_assoc, ← mul_assoc, h.ortho hi, zero_mul, zero_mul, zero_mul]
  have hrowD : ∀ j, e i₁ * D * e j = 0 := fun j => by
    rw [hDs.row_eq_zero h hi₁, zero_mul]
  have hcolD : ∀ i, e i * D * e l = 0 := fun i => by
    rw [mul_assoc, hDs.col_eq_zero h hl, mul_zero]
  constructor
  · intro i j j' hj hj'
    rw [hent] at hj hj'
    by_cases hi : i = i₁
    · subst hi
      rw [hrowD, add_zero] at hj hj'
      split_ifs at hj hj' with h1 h2 <;> simp_all
    · simp only [hi, false_and, ite_false, zero_add] at hj hj'
      exact hD.1 i j j' hj hj'
  · intro i i' j hi hi'
    rw [hent] at hi hi'
    by_cases hj : j = l
    · subst hj
      rw [hcolD, add_zero] at hi hi'
      split_ifs at hi hi' with h1 h2 <;> simp_all
    · simp only [hj, and_false, ite_false, zero_add] at hi hi'
      exact hD.2 i i' j hi hi'

omit h in
/-- In a finite family of comparable principal right ideals there is a largest one. -/
theorem exists_max_of_comparable {κ : Type*} [Finite κ] [Nonempty κ] (y : κ → A)
    (hc : ∀ i k, (∃ r, y i = y k * r) ∨ (∃ r, y k = y i * r)) :
    ∃ i₀, ∀ i, ∃ s, y i = y i₀ * s := by
  classical
  have := Fintype.ofFinite κ
  suffices ∀ S : Finset κ, S.Nonempty → ∃ i₀ ∈ S, ∀ i ∈ S, ∃ s, y i = y i₀ * s by
    obtain ⟨i₀, -, hi₀⟩ := this Finset.univ Finset.univ_nonempty
    exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a S _ ih =>
    intro _
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨a, by simp, fun i hi => ⟨1, ?_⟩⟩
      obtain rfl : i = a := by simpa using hi
      rw [mul_one]
    obtain ⟨i₀, hi₀S, hi₀⟩ := ih hS
    rcases hc a i₀ with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨i₀, Finset.mem_insert_of_mem hi₀S, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨r, hr⟩
      · exact hi₀ i hi
    · refine ⟨a, Finset.mem_insert_self a S, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨1, (mul_one _).symm⟩
      · obtain ⟨s, hs⟩ := hi₀ i hi
        exact ⟨r * s, by rw [hs, hr, mul_assoc]⟩

/-- **Completion at a clean pivot.**  If row `i₁` and column `l` of `x` vanish outside the entry
`(i₁, l)`, the monomial reduction of the complementary minor finishes the job. -/
theorem exists_pmono_of_clean [DecidableEq ι] {S : Finset ι} {i₁ : ι} (hi₁ : i₁ ∈ S)
    (ih : ∀ (T : Finset ι) (b : A), Supp e (S.erase i₁) T b →
      ∃ U V, Fix e (S.erase i₁) U ∧ Fix e T V ∧ PMono e (U * b * V))
    {T : Finset ι} {l : ι} {x : A} (hx : Supp e S T x)
    (hrow : e i₁ * x = e i₁ * x * e l) (hcol : x * e l = e i₁ * x * e l) :
    ∃ U V, Fix e S U ∧ Fix e T V ∧ PMono e (U * x * V) := by
  have hi₁' : i₁ ∉ S.erase i₁ := Finset.notMem_erase i₁ S
  have hl' : l ∉ T.erase l := Finset.notMem_erase l T
  have hx' : Supp e (S.erase i₁) (T.erase l) ((1 - e i₁) * x) := by
    intro i j hij
    by_cases hi : i = i₁
    · subst hi
      exact absurd (by rw [← mul_assoc (e i), mul_sub, mul_one, h.idem, sub_self, zero_mul,
        zero_mul]) hij
    have hie : e i * (1 - e i₁) = e i := by rw [mul_sub, mul_one, h.ortho hi, sub_zero]
    rw [← mul_assoc, hie] at hij
    obtain ⟨hiS, hjT⟩ := hx i j hij
    refine ⟨Finset.mem_erase.2 ⟨hi, hiS⟩, Finset.mem_erase.2 ⟨fun hj => hij ?_, hjT⟩⟩
    subst hj
    rw [mul_assoc, hcol, ← mul_assoc, ← mul_assoc, h.ortho hi, zero_mul, zero_mul]
  obtain ⟨U, V, hU, hV, hD⟩ := ih (T.erase l) _ hx'
  refine ⟨U, V, hU.mono (Finset.erase_subset _ _), hV.mono (Finset.erase_subset _ _), ?_⟩
  have hsplit : U * x * V = e i₁ * x * e l + U * ((1 - e i₁) * x) * V := by
    have h1 : U * e i₁ = e i₁ := (hU.2 i₁ hi₁').2
    have h2 : e l * V = e l := (hV.2 l hl').1
    have h3 : e i₁ * x * V = e i₁ * x * e l := by
      conv_lhs => rw [hrow]
      rw [mul_assoc _ (e l), h2]
    rw [sub_mul 1 (e i₁) x, one_mul, mul_sub, ← mul_assoc U (e i₁), h1, sub_mul, h3]
    abel
  rw [hsplit]
  exact pmono_add_single h hD (hx'.fix_mul h hU hV) hi₁' hl'
    (by rw [← mul_assoc, ← mul_assoc, h.idem, mul_assoc _ (e l), h.idem])

/-- **One step of the monomial reduction** (Tuganbaev 11.53(2)(i)): reduce the rows other than
`i₁` (induction), clear the entries of row `i₁` that are left multiples of the unique entry of
their column (row operations), pick an entry `(i₁, l)` generating the largest right ideal of
row `i₁`, clear the rest of the row with column operations and the rest of column `l` with a
row operation, and finish with `exists_pmono_of_clean`. -/
theorem exists_pmono_step [DecidableEq ι] (hrow : RowComparable e)
    (hcu : ∀ i, CU (e i)) {S : Finset ι} {i₁ : ι} (hi₁ : i₁ ∈ S)
    (ih : ∀ (T : Finset ι) (b : A), Supp e (S.erase i₁) T b →
      ∃ U V, Fix e (S.erase i₁) U ∧ Fix e T V ∧ PMono e (U * b * V))
    (T : Finset ι) (b : A) (hb : Supp e S T b) :
    ∃ U V, Fix e S U ∧ Fix e T V ∧ PMono e (U * b * V) := by
  classical
  have hsub : S.erase i₁ ⊆ S := Finset.erase_subset _ _
  have hi₁' : i₁ ∉ S.erase i₁ := Finset.notMem_erase i₁ S
  -- the rows other than `i₁`
  have hb' : Supp e (S.erase i₁) T ((1 - e i₁) * b) := by
    intro i j hij
    by_cases hi : i = i₁
    · subst hi
      exact absurd (by rw [← mul_assoc (e i), mul_sub, mul_one, h.idem, sub_self, zero_mul,
        zero_mul]) hij
    have hie : e i * (1 - e i₁) = e i := by rw [mul_sub, mul_one, h.ortho hi, sub_zero]
    rw [← mul_assoc, hie] at hij
    exact ⟨Finset.mem_erase.2 ⟨hi, (hb i j hij).1⟩, (hb i j hij).2⟩
  obtain ⟨U₂, V₂, hU₂, hV₂, hd⟩ := ih T _ hb'
  obtain ⟨d, hd_def⟩ : ∃ d, d = U₂ * ((1 - e i₁) * b) * V₂ := ⟨_, rfl⟩
  rw [← hd_def] at hd
  have hds : Supp e (S.erase i₁) T d := hd_def ▸ hb'.fix_mul h hU₂ hV₂
  obtain ⟨c, hc_def⟩ : ∃ c, c = U₂ * b * V₂ := ⟨_, rfl⟩
  have hcs : Supp e S T c := hc_def ▸ hb.fix_mul h (hU₂.mono hsub) hV₂
  have hU₂i : U₂ * e i₁ = e i₁ := (hU₂.2 i₁ hi₁').2
  have hdc : d = c - e i₁ * b * V₂ := by
    rw [hd_def, hc_def, sub_mul 1 (e i₁) b, one_mul, mul_sub, ← mul_assoc U₂ (e i₁), hU₂i,
      sub_mul]
  have hrowc : ∀ k, k ≠ i₁ → e k * c = e k * d := fun k hk => by
    rw [hdc, mul_sub, show e k * (e i₁ * b * V₂) = e k * e i₁ * b * V₂ by simp only [mul_assoc],
      h.ortho hk, zero_mul, zero_mul, sub_zero]
  have hrowd : e i₁ * d = 0 := hds.row_eq_zero h hi₁'
  have hkS : ∀ k l, e k * d * e l ≠ 0 → k ≠ i₁ ∧ k ∈ S := fun k l hkl =>
    ⟨fun hk => hi₁' (hk ▸ (hds k l hkl).1), hsub (hds k l hkl).1⟩
  -- row operations clearing the entries of row `i₁` divisible by their column's entry
  let β : ι → Prop := fun l => ∃ k, e k * d * e l ≠ 0 ∧ ∃ w, e i₁ * c * e l = w * (e k * d * e l)
  have hβ : ∀ l, β l → ∃ k, e k * d * e l ≠ 0 ∧ ∃ w, e i₁ * c * e l = w * (e k * d * e l) :=
    fun l hl => hl
  choose! kf hkf wf hwf using hβ
  obtain ⟨N, hN_def⟩ : ∃ N : A, N = ∑ l, if β l then e i₁ * wf l * e (kf l) else 0 :=
    ⟨_, rfl⟩
  have hNe : e i₁ * N = N := by
    rw [hN_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, h.idem]
    · rw [mul_zero]
  have hNe' : N * e i₁ = 0 := by
    rw [hN_def, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · rw [mul_assoc, h.ortho (hkS _ _ (hkf l hl)).1, mul_zero]
    · rw [zero_mul]
  have hNN : N * N = 0 := by
    calc N * N = N * e i₁ * N := by rw [mul_assoc, hNe]
      _ = 0 := by rw [hNe', zero_mul]
  have hNfix : Fix e S (1 - N) := fix_one_sub hNN fun i hi => by
    have hii : i ≠ i₁ := fun h' => hi (h' ▸ hi₁)
    refine ⟨by rw [← hNe, ← mul_assoc, h.ortho hii, zero_mul], ?_⟩
    rw [hN_def, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · have hki : kf l ≠ i := fun h' => hi (h' ▸ (hkS _ _ (hkf l hl)).2)
      rw [mul_assoc, h.ortho hki, mul_zero]
    · rw [zero_mul]
  have hNc : N * c = ∑ l, if β l then e i₁ * c * e l else 0 := by
    rw [hN_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · have hk := hkS _ _ (hkf l hl)
      calc e i₁ * wf l * e (kf l) * c = e i₁ * wf l * (e (kf l) * c) := by rw [mul_assoc]
        _ = e i₁ * wf l * (e (kf l) * d * e l) := by
          rw [hrowc _ hk.1, hd.row_eq h (hkf l hl), mul_assoc _ (e l) (e l), h.idem]
        _ = e i₁ * (e i₁ * c * e l) := by rw [hwf l hl, mul_assoc]
        _ = e i₁ * c * e l := by rw [← mul_assoc, ← mul_assoc, h.idem]
    · rw [zero_mul]
  obtain ⟨c', hc'_def⟩ : ∃ c', c' = (1 - N) * c := ⟨_, rfl⟩
  have hc's : Supp e S T c' := by
    rw [hc'_def, show (1 - N) * c = (1 - N) * c * 1 by rw [mul_one]]
    exact hcs.fix_mul h hNfix (fix_one T)
  have hrowc' : ∀ k, k ≠ i₁ → e k * c' = e k * d := fun k hk => by
    rw [hc'_def, sub_mul, one_mul, mul_sub, ← hNe,
      show e k * (e i₁ * N * c) = e k * e i₁ * N * c by simp only [mul_assoc],
      h.ortho hk, zero_mul, zero_mul, sub_zero, hrowc k hk]
  have hentc' : ∀ j, e i₁ * c' * e j = if β j then 0 else e i₁ * c * e j := by
    intro j
    have : e i₁ * (N * c) * e j = if β j then e i₁ * c * e j else 0 := by
      rw [hNc, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · split_ifs
        · rw [show e i₁ * (e i₁ * c * e j) * e j = e i₁ * e i₁ * c * (e j * e j) by
            simp only [mul_assoc], h.idem, h.idem]
        · rw [mul_zero, zero_mul]
      · intro l _ hlj
        split_ifs
        · rw [show e i₁ * (e i₁ * c * e l) * e j = e i₁ * (e i₁ * c) * (e l * e j) by
            simp only [mul_assoc], h.ortho hlj, mul_zero]
        · rw [mul_zero, zero_mul]
      · simp
    rw [hc'_def, sub_mul, one_mul, mul_sub, sub_mul, this]
    split_ifs <;> simp
  -- the largest entry of row `i₁`
  let ρ : ι → A := fun l => e i₁ * c' * e l
  have hρ1 : ∀ l, e i₁ * ρ l = ρ l := fun l => by
    simp only [ρ, ← mul_assoc, h.idem]
  have : Nonempty ι := ⟨i₁⟩
  obtain ⟨l, hl⟩ := exists_max_of_comparable ρ fun i k => by
    by_cases hik : i = k
    · subst k
      exact Or.inl ⟨1, (mul_one _).symm⟩
    exact hrow i₁ i k hik _ _ (hρ1 i) (hρ1 k)
      (by simp only [ρ, mul_assoc, h.idem]) (by simp only [ρ, mul_assoc, h.idem])
  choose y hy using hl
  by_cases hρ0 : ρ l = 0
  · -- row `i₁` is already zero, and `c' = d`
    refine ⟨(1 - N) * U₂, V₂, hNfix.mul (hU₂.mono hsub), hV₂, ?_⟩
    have hcd : c' = d := by
      rw [← sub_eq_zero]
      refine h.eq_zero_of_ent _ fun i j => ?_
      rw [mul_sub, sub_mul, sub_eq_zero]
      by_cases hi : i = i₁
      · subst hi
        rw [hrowd, zero_mul]
        change ρ j = 0
        rw [hy j, hρ0, zero_mul]
      · rw [hrowc' i hi]
    rw [show (1 - N) * U₂ * b * V₂ = c' by rw [hc'_def, hc_def]; simp only [mul_assoc], hcd]
    exact hd
  have hlT : l ∈ T := (hc's i₁ l hρ0).2
  have hnβ : ¬ β l := fun hβl => hρ0 (by change e i₁ * c' * e l = 0; rw [hentc']; simp [hβl])
  have hρl : ρ l = e i₁ * c * e l := by change e i₁ * c' * e l = _; rw [hentc']; simp [hnβ]
  -- column operations clearing row `i₁` outside `l`
  obtain ⟨N₂, hN₂_def⟩ : ∃ N₂ : A, N₂ = ∑ j ∈ T.erase l, e l * y j * e j := ⟨_, rfl⟩
  have hN₂e : e l * N₂ = N₂ := by
    rw [hN₂_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← mul_assoc, h.idem]
  have hN₂e' : N₂ * e l = 0 := by
    rw [hN₂_def, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [mul_assoc, h.ortho (Finset.ne_of_mem_erase hj), mul_zero]
  have hN₂N₂ : N₂ * N₂ = 0 := by
    calc N₂ * N₂ = N₂ * e l * N₂ := by rw [mul_assoc, hN₂e]
      _ = 0 := by rw [hN₂e', zero_mul]
  have hN₂fix : Fix e T (1 - N₂) := fix_one_sub hN₂N₂ fun i hi => by
    have hli : i ≠ l := fun h' => hi (h' ▸ hlT)
    refine ⟨by rw [← hN₂e, ← mul_assoc, h.ortho hli, zero_mul], ?_⟩
    rw [hN₂_def, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h' => hi (h' ▸ Finset.mem_of_mem_erase hj)
    rw [mul_assoc, h.ortho hji, mul_zero]
  obtain ⟨c'', hc''_def⟩ : ∃ c'', c'' = c' * (1 - N₂) := ⟨_, rfl⟩
  have hc''s : Supp e S T c'' := by
    rw [hc''_def, show c' * (1 - N₂) = 1 * c' * (1 - N₂) by rw [one_mul]]
    exact hc's.fix_mul h (fix_one S) hN₂fix
  have hterm : ∀ k j, k ≠ j → e i₁ * (c' * (e l * y k * e k)) * e j = 0 := fun k j hkj => by
    rw [show e i₁ * (c' * (e l * y k * e k)) * e j = e i₁ * c' * (e l * y k) * (e k * e j) by
      simp only [mul_assoc], h.ortho hkj, mul_zero]
  have hrowc'' : e i₁ * c'' = ρ l := by
    rw [h.row_eq, Finset.sum_eq_single l]
    · rw [hc''_def, mul_sub c' 1 N₂, mul_one, mul_sub (e i₁), sub_mul,
        show e i₁ * (c' * N₂) * e l = e i₁ * c' * (N₂ * e l) by simp only [mul_assoc], hN₂e',
        mul_zero, sub_zero]
    · intro j _ hjl
      rw [hc''_def, mul_sub c' 1 N₂, mul_one, mul_sub (e i₁), sub_mul, sub_eq_zero, hN₂_def,
        Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      by_cases hjT : j ∈ T
      · rw [Finset.sum_eq_single j]
        · rw [show e i₁ * (c' * (e l * y j * e j)) * e j = ρ l * y j * e j by
            simp only [ρ, mul_assoc, h.idem], ← hy j]
          simp only [ρ, mul_assoc, h.idem]
        · intro k _ hkj
          exact hterm k j hkj
        · intro hj; exact absurd (Finset.mem_erase.2 ⟨hjl, hjT⟩) hj
      · rw [Finset.sum_eq_zero]
        · change ρ j = 0
          by_contra hρj
          exact hjT (hc's i₁ j hρj).2
        · intro k hk
          exact hterm k j fun h' => hjT (h' ▸ Finset.mem_of_mem_erase hk)
    · simp
  have hcolc'' : c'' * e l = c' * e l := by
    rw [hc''_def, mul_sub, mul_one, sub_mul, mul_assoc c', hN₂e', mul_zero, sub_zero]
  have hentc''k : ∀ k, k ≠ i₁ → e k * c'' * e l = e k * d * e l := fun k hk => by
    rw [mul_assoc, hcolc'', ← mul_assoc, hrowc' k hk]
  have hρc'' : e i₁ * c'' * e l = ρ l := by
    rw [hrowc'', show ρ l = e i₁ * c' * e l from rfl, mul_assoc _ (e l), h.idem]
  have hρ2 : ρ l * e l = ρ l := by simp only [ρ, mul_assoc, h.idem]
  -- clear column `l` with one row operation, then finish
  have hfinish : ∀ (W : A), Fix e S W → ∀ x, x = W * c'' → e i₁ * x = e i₁ * x * e l →
      x * e l = e i₁ * x * e l →
      ∃ U V, Fix e S U ∧ Fix e T V ∧ PMono e (U * b * V) := by
    intro W hW x hx hrow hcol
    have hxs : Supp e S T x := by
      rw [hx, show W * c'' = W * c'' * 1 by rw [mul_one]]
      exact hc''s.fix_mul h hW (fix_one T)
    obtain ⟨U₅, V₅, hU₅, hV₅, hP⟩ := exists_pmono_of_clean h hi₁ ih hxs hrow hcol
    refine ⟨U₅ * W * (1 - N) * U₂, V₂ * (1 - N₂) * V₅,
      ((hU₅.mul hW).mul hNfix).mul (hU₂.mono hsub), (hV₂.mul hN₂fix).mul hV₅, ?_⟩
    rw [show U₅ * W * (1 - N) * U₂ * b * (V₂ * (1 - N₂) * V₅) = U₅ * x * V₅ by
      rw [hx, hc''_def, hc'_def, hc_def]; simp only [mul_assoc]]
    exact hP
  by_cases hk : ∃ k, e k * d * e l ≠ 0
  · obtain ⟨k, hkl⟩ := hk
    have hk' := hkS k l hkl
    obtain ⟨m, hm⟩ : ∃ m, m = e k * d * e l := ⟨_, rfl⟩
    have hm2 : m * e l = m := by rw [hm, mul_assoc, h.idem]
    obtain ⟨w, hw⟩ : ∃ w, m = w * ρ l := by
      rcases hcu l m (ρ l) hm2 hρ2 with hw | ⟨w, hw⟩
      · exact hw
      · exact absurd ⟨k, hkl, w, by rw [← hρl, hw, hm]⟩ hnβ
    obtain ⟨N₃, hN₃⟩ : ∃ N₃, N₃ = e k * w * e i₁ := ⟨_, rfl⟩
    have hN₃N₃ : N₃ * N₃ = 0 := by
      rw [hN₃, show e k * w * e i₁ * (e k * w * e i₁) = e k * w * (e i₁ * e k) * (w * e i₁) by
        simp only [mul_assoc], h.ortho (Ne.symm hk'.1), mul_zero, zero_mul]
    have hN₃fix : Fix e S (1 - N₃) := fix_one_sub hN₃N₃ fun i hi => by
      have hki : i ≠ k := fun h' => hi (h' ▸ hk'.2)
      have hii : i₁ ≠ i := fun h' => hi (h' ▸ hi₁)
      exact ⟨by rw [hN₃, ← mul_assoc, ← mul_assoc, h.ortho hki, zero_mul, zero_mul],
        by rw [hN₃, mul_assoc, h.ortho hii, mul_zero]⟩
    have hN₃c'' : N₃ * c'' = m := by
      rw [hN₃, mul_assoc, hrowc'', mul_assoc, ← hw, hm, ← mul_assoc, ← mul_assoc, h.idem]
    have hi₁m : e i₁ * m = 0 := by
      rw [hm, ← mul_assoc, ← mul_assoc, h.ortho (Ne.symm hk'.1), zero_mul, zero_mul]
    have hcolc' : c' * e l = ρ l + m := by
      rw [h.col_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        Finset.sum_eq_single_of_mem k (Finset.mem_erase.2 ⟨hk'.1, Finset.mem_univ k⟩)]
      · rw [hrowc' k hk'.1, hm]
      · intro j hj hjk
        have hji : j ≠ i₁ := Finset.ne_of_mem_erase hj
        rw [hrowc' j hji]
        by_contra h0
        exact hjk (hd.2 j k l h0 hkl)
    refine hfinish (1 - N₃) hN₃fix _ rfl ?_ ?_
    · rw [sub_mul, one_mul, hN₃c'', mul_sub, hrowc'', hi₁m, sub_zero, hρ2]
    · rw [sub_mul, one_mul, hN₃c'', sub_mul, hm2, mul_sub, hrowc'', hi₁m, sub_zero, hcolc'',
        hcolc', add_sub_cancel_right, hρ2]
  · push Not at hk
    refine hfinish 1 (fix_one S) _ (one_mul _).symm ?_ ?_
    · rw [hrowc'', hρ2]
    · rw [hρc'', hcolc'', h.col_eq, Finset.sum_eq_single i₁]
      · intro j _ hji
        rw [hrowc' j hji, hk j]
      · simp

end Mono

/-! ### Diagonalization and the Ore condition -/

section Diag

variable {e : ι → A} (h : Frame e)
include h

/-- **Tuganbaev 11.53(2)(i).**  Every element supported on `S × T` becomes monomial after
multiplication by units fixing the rows outside `S` and the columns outside `T`. -/
theorem Frame.exists_pmono (hrow : RowComparable e) (hcu : ∀ i, CU (e i)) (S : Finset ι) :
    ∀ (T : Finset ι) (b : A), Supp e S T b →
      ∃ U V, Fix e S U ∧ Fix e T V ∧ PMono e (U * b * V) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T b hb
    rcases S.eq_empty_or_nonempty with rfl | ⟨i₁, hi₁⟩
    · refine ⟨1, 1, fix_one _, fix_one _, ?_⟩
      rw [supp_empty h hb]
      exact ⟨fun i j j' h0 => absurd (by simp) h0, fun i i' j h0 => absurd (by simp) h0⟩
    · exact exists_pmono_step h hrow hcu hi₁ (fun T b hb => ih _ (Finset.erase_ssubset hi₁) T b hb) T b hb

omit h [Fintype ι] in
/-- A monomial element is supported on the graph of a permutation. -/
theorem exists_perm_of_pmono [Finite ι] {x : A} (hx : PMono e x) :
    ∃ π : Equiv.Perm ι, ∀ i j, j ≠ π i → e i * x * e j = 0 := by
  classical
  let p : ι → Prop := fun i => ∃ j, e i * x * e j ≠ 0
  let q : ι → Prop := fun j => ∃ i, e i * x * e j ≠ 0
  let f : {i // p i} → {j // q j} := fun i => ⟨i.property.choose, i.val, i.property.choose_spec⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i i' hii' => Subtype.ext ?_, fun j => ?_⟩
    · have h1 := i.property.choose_spec
      have h2 := i'.property.choose_spec
      have hj : i.property.choose = i'.property.choose := congrArg Subtype.val hii'
      rw [hj] at h1
      exact hx.2 _ _ _ h1 h2
    · obtain ⟨i, hi⟩ := j.property
      exact ⟨⟨i, j.val, hi⟩, Subtype.ext (hx.1 _ _ _ (⟨j.val, hi⟩ : p i).choose_spec hi)⟩
  refine ⟨(Equiv.ofBijective f hf).extendSubtype, fun i j hij => by_contra fun h0 => hij ?_⟩
  have hpi : p i := ⟨j, h0⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ hpi]
  exact hx.1 _ _ _ h0 hpi.choose_spec

omit h in
theorem pow_of_perm (π : Equiv.Perm ι) {x : A} (hx : ∀ i j, j ≠ π i → e i * x * e j = 0)
    (hortho : ∀ i j, i ≠ j → e i * e j = 0) (hsum : ∑ k, e k = 1)
    (hidem : ∀ k, e k * e k = e k) :
    ∀ n : ℕ, ∀ i j, j ≠ (π ^ n) i → e i * x ^ n * e j = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    rw [pow_zero, mul_one, hortho i j (by simpa using hij.symm)]
  | succ n ih =>
    intro i j hij
    have hsplit : e i * x ^ (n + 1) * e j = ∑ k, (e i * x * e k) * (e k * x ^ n * e j) := by
      rw [pow_succ', show e i * (x * x ^ n) * e j = ∑ k, e i * x * e k * (x ^ n * e j) by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]; simp only [mul_assoc]]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc (e k), ← mul_assoc (e i * x * e k) (e k), mul_assoc (e i * x) (e k) (e k),
        hidem]
    rw [hsplit]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = π i
    · subst hk
      rw [ih (π i) j (by rwa [pow_succ, Equiv.Perm.mul_apply] at hij), mul_zero]
    · rw [hx i k hk, zero_mul]

/-- **Tuganbaev 11.55(1).**  For every `r` there are units `U, V` and `n ≥ 1` with `(U r V)ⁿ`
diagonal. -/
theorem Frame.exists_pow_diag (hrow : RowComparable e) (hcu : ∀ i, CU (e i)) (r : A) :
    ∃ U V : A, IsUnit U ∧ IsUnit V ∧ ∃ n, 0 < n ∧
      ∀ i j, i ≠ j → e i * (U * r * V) ^ n * e j = 0 := by
  obtain ⟨U, V, hU, hV, hP⟩ := h.exists_pmono hrow hcu Finset.univ Finset.univ r
    (fun i j _ => ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  obtain ⟨π, hπ⟩ := exists_perm_of_pmono hP
  refine ⟨U, V, hU.1, hV.1, orderOf π, orderOf_pos π, fun i j hij => ?_⟩
  refine pow_of_perm π hπ (fun _ _ => h.ortho) h.sum_eq h.idem _ i j ?_
  rw [pow_orderOf_eq_one]
  exact Ne.symm hij

end Diag

section

variable {e : ι → A} (h : Fam e)
include h

theorem exists_pmono (S : Finset ι) (T : Finset ι) (b : A) (hb : Supp e S T b) :
    ∃ U V, Fix e S U ∧ Fix e T V ∧ PMono e (U * b * V) :=
  h.frame.exists_pmono h.rowComparable h.cu S T b hb

theorem exists_pow_diag (r : A) :
    ∃ U V : A, IsUnit U ∧ IsUnit V ∧ ∃ n, 0 < n ∧
      ∀ i j, i ≠ j → e i * (U * r * V) ^ n * e j = 0 :=
  h.frame.exists_pow_diag h.rowComparable h.cu r

/-- **Tuganbaev 11.70(2), right Ore condition.**  In a serial ring, for a regular `r` and any `a`
there is a regular `x` with `a x ∈ r A`. -/
theorem exists_mul_eq_of_mem_nonZeroDivisors (a : A) {r : A}
    (hr : r ∈ nonZeroDivisors A) : ∃ x ∈ nonZeroDivisors A, ∃ z, a * x = r * z := by
  obtain ⟨U, V, hU, hV, n, hn, hD⟩ := exists_pow_diag h r
  set D := (U * r * V) ^ n with hD_def
  have hDreg : D ∈ nonZeroDivisors A :=
    pow_mem (mul_mem (mul_mem hU.mem_nonZeroDivisors hr) hV.mem_nonZeroDivisors) n
  let t : ι → A := fun i => e i * D * e i
  have ht1 : ∀ i, e i * t i = t i := fun i => by simp only [t, ← mul_assoc, h.idem]
  have ht2 : ∀ i, t i * e i = t i := fun i => by simp only [t, mul_assoc, h.idem]
  obtain ⟨u, hu1, hu2, hug, z, hz⟩ := exists_diag_mul_eq h t ht1 ht2
    (fun i => good_of_diag h hDreg hD i) (U * a)
  refine ⟨∑ j, u j, mem_nonZeroDivisors_sum h u hu1 hu2 hug,
    V * (U * r * V) ^ (n - 1) * z, hU.mul_left_cancel ?_⟩
  rw [← h.eq_sum_diag D hD] at hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← mul_assoc U a, hz, hD_def, pow_succ', Nat.add_sub_cancel]
  simp only [mul_assoc]

end

/-! ### Assembly -/

/-- The left Ore condition for the regular elements gives `P_94.left`. -/
theorem P_94_left_of_forall_exists {R : Type u} [Ring R]
    (h : ∀ (r s : R), s ∈ nonZeroDivisors R → ∃ s' ∈ nonZeroDivisors R, ∃ r', s' * r = r' * s) :
    P_94.left R := by
  choose s' hs' r' hr' using h
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ r' r s s.property
    oreDenom := fun r s ↦ ⟨s' r s s.property, hs' r s s.property⟩
    ore_eq := fun r s ↦ hr' r s s.property }⟩

variable {e : ι → A}

theorem Frame.mop (h : Frame e) : Frame (fun i => MulOpposite.op (e i)) :=
  ⟨⟨⟨fun i => show MulOpposite.op (e i) * MulOpposite.op (e i) = MulOpposite.op (e i) by
          rw [← MulOpposite.op_mul, h.idem],
        fun i j hij => by simp [← MulOpposite.op_mul, h.ortho hij.symm]⟩,
      by rw [← Finset.op_sum, h.sum_eq, MulOpposite.op_one]⟩⟩

theorem Fam.mop (h : Fam e) : Fam (fun i => MulOpposite.op (e i)) where
  coi := h.frame.mop.coi
  ru i := ru_op (h.cu i)
  cu i := cu_op (h.ru i)

/-- **Tuganbaev 11.70(2)** (Gregul–Kirichenko): the regular elements of a ring with a serial
family of idempotents form a left and a right Ore set. -/
theorem P_94_left_right_of_fam (h : Fam e) : P_94.left A ∧ P_94.right A := by
  classical
  constructor
  · refine P_94_left_of_forall_exists fun r s hs => ?_
    obtain ⟨x, hx, z, hxz⟩ := exists_mul_eq_of_mem_nonZeroDivisors h.mop (op r)
      (op_mem_nonZeroDivisors hs)
    refine ⟨unop x, unop_mem_nonZeroDivisors hx, unop z, ?_⟩
    simpa using congrArg unop hxz
  · refine P_94_left_of_forall_exists fun r s hs => ?_
    obtain ⟨x, hx, z, hxz⟩ := exists_mul_eq_of_mem_nonZeroDivisors h (unop r)
      (unop_mem_nonZeroDivisors hs)
    refine ⟨op x, op_mem_nonZeroDivisors hx, op z, ?_⟩
    apply unop_injective
    simpa using hxz

/-- A left and right serial ring carries a serial family of idempotents. -/
theorem exists_fam (h77l : P_77.left A) (h77r : P_77.right A) :
    ∃ (κ : Type u) (_ : Fintype κ) (e : κ → A), Fam e := by
  obtain ⟨κ, _, x, hx, hxcu⟩ := exists_family_left h77l
  obtain ⟨ι, _, y, hy, hycu⟩ := exists_family_left (R := Aᵐᵒᵖ) h77r
  have hidem : ∀ i, IsIdempotentElem (unop (y i)) := fun i =>
    show unop (y i) * unop (y i) = unop (y i) by rw [← unop_mul, (hy.idem i).eq]
  refine ⟨ι, inferInstance, fun i => unop (y i), ⟨⟨hidem, fun i j hij => ?_⟩, ?_⟩,
    fun i => ru_unop (hycu i),
    fun i => cu_of_family (hidem i) (ru_unop (hycu i)) hx.complete hxcu hx.idem⟩
  · change unop (y i) * unop (y j) = 0
    rw [← unop_mul, hy.ortho hij.symm, unop_zero]
  · rw [← Finset.unop_sum, hy.complete, unop_one]

/-- **Serial rings are Ore rings** (Tuganbaev 11.70(2), Gregul–Kirichenko). -/
theorem P_94_left_right_of_serial (h77l : P_77.left A) (h77r : P_77.right A) :
    P_94.left A ∧ P_94.right A := by
  obtain ⟨κ, _, e, he⟩ := exists_fam h77l h77r
  exact P_94_left_right_of_fam he

end SerialOre

end DartLean
