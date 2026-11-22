module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.RingProperties.P_96.Def

import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100963` — NI ∧ exchange ⟹ quasi-duo (left)

Own argument.  A longer route
is: NI makes `eR(1 - e)` square-zero hence inside `J`, so (idempotents lifting in an exchange
ring) `R ⧸ J` is an abelian exchange ring, and abelian exchange rings are quasi-duo
(H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. **37** (1995) 21–31, Thm 3.1).  The proof below
is direct and elementary.  Nontriviality is not used.

Let `L` be a maximal left ideal, `x ∈ L`, `r ∈ R`; we show `x r ∈ L`.

1. *Nilpotents lie in `L`* (`NIExchangeQD.mem_of_isNilpotent`): if `n ∉ L` is nilpotent then
   `l + b n = 1` with `l ∈ L`; NI makes `b n` nilpotent, so `l = 1 - b n` is a unit: `L = ⊤`.
2. *Idempotents commute with everything modulo `L`*: for idempotent `e`,
   `e r - r e = e r (1 - e) - (1 - e) r e` is a difference of square-zero elements, nilpotent by
   NI, hence in `L` by step 1.
3. Suppose `x r ∉ L`.  Maximality gives `l + b x r = 1` with `l ∈ L`.  Put `a := r b x ∈ L`; then
   `(1 - a) r = r l ∈ L`.  Exchange (left form, `P47.left_exchange_of_right`) gives `s, t` with
   `e := s a` idempotent and `s a + t (1 - a) = 1`.  Now `e ∈ L`, so `r e ∈ L` and by step 2
   `e r ∈ L`; also `t (1 - a) r ∈ L`.  Hence `r = e r + t (1 - a) r ∈ L`, so `x r ∈ L`:
   contradiction.
-/

namespace NIExchangeQD

variable {R : Type u} [Ring R]

/-- Outside a maximal left ideal `L`, every `y` satisfies `l + b y = 1` for some `l ∈ L`. -/
theorem exists_add_mul_eq_one {L : Ideal R} (hL : L.IsMaximal) {y : R} (hy : y ∉ L) :
    ∃ l ∈ L, ∃ b : R, l + b * y = 1 := by
  have htop : L ⊔ Ideal.span {y} = ⊤ := by
    refine hL.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hy ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h1 : (1 : R) ∈ L ⊔ Ideal.span {y} := htop ▸ Submodule.mem_top
  obtain ⟨l, hl, z, hz, hlz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨l, hl, b, hlz⟩

/-- In an NI ring every nilpotent element lies in every maximal left ideal. -/
theorem mem_of_isNilpotent (hni : P_33 R) {L : Ideal R} (hL : L.IsMaximal) {n : R}
    (hn : IsNilpotent n) : n ∈ L := by
  by_contra hnL
  obtain ⟨l, hl, b, hlb⟩ := exists_add_mul_eq_one hL hnL
  have hu : IsUnit l := by
    rw [show l = 1 - b * n by rw [← hlb]; abel]
    exact IsNilpotent.isUnit_one_sub (hni.2.1 n b hn)
  exact hL.ne_top (Ideal.eq_top_of_isUnit_mem L hl hu)

/-- In an NI ring, idempotents commute with everything modulo a maximal left ideal. -/
theorem mul_sub_mul_mem (hni : P_33 R) {L : Ideal R} (hL : L.IsMaximal) {e : R}
    (he : IsIdempotentElem e) (r : R) : e * r - r * e ∈ L := by
  have hsq : ∀ u v w : R, v * u = 0 → IsNilpotent (u * w * v) := fun u v w h =>
    ⟨2, by rw [sq, show u * w * v * (u * w * v) = u * w * (v * u) * w * v by noncomm_ring, h,
      mul_zero, zero_mul, zero_mul]⟩
  have h1 : IsNilpotent (e * r * (1 - e)) := hsq _ _ _ (by rw [sub_mul, one_mul, he.eq, sub_self])
  have h2 : IsNilpotent ((1 - e) * r * e) := hsq _ _ _ (by rw [mul_sub, mul_one, he.eq, sub_self])
  have h2' : IsNilpotent (-1 * ((1 - e) * r * e)) := hni.2.1 _ (-1) h2
  have hsum := hni.1 _ _ h1 h2'
  have : e * r - r * e = e * r * (1 - e) + -1 * ((1 - e) * r * e) := by
    have hee : e * e = e := he.eq
    calc e * r - r * e = e * r - e * r * e - (r * e - e * r * e) := by noncomm_ring
      _ = e * r - e * r * (e * e) - (r * e - e * (r * e)) := by rw [hee]; noncomm_ring
      _ = _ := by rw [hee]; noncomm_ring
  rw [this]
  exact mem_of_isNilpotent hni hL hsum

end NIExchangeQD

variable {R : Type u} [Ring R]

/-- **T_100963** (side codes `0:33 ∧ 0:47 ⟹ 2:96`): *NI ∧ exchange ⟹ left quasi-duo* (every maximal
left ideal is two-sided). -/
@[dart_ring_theorem]
theorem T_100963 : P_33 R ∧ P_47 R → P_96.left R := by
  rintro ⟨hni, hex⟩ L hL x hx r
  by_contra hxr
  have hr : r ∉ L := fun h => hxr (L.mul_mem_left x h)
  obtain ⟨l, hl, b, hlb⟩ := NIExchangeQD.exists_add_mul_eq_one hL hxr
  set a := r * b * x with ha
  have haL : a ∈ L := L.mul_mem_left _ hx
  have h1a : (1 - a) * r ∈ L := by
    have : (1 - a) * r = r * l := by
      rw [ha, show l = 1 - b * (x * r) by rw [← hlb]; abel]
      noncomm_ring
    rw [this]
    exact L.mul_mem_left r hl
  obtain ⟨s, t, he, -, hst⟩ := P47.left_exchange_of_right (add_sub_cancel a 1) (hex a (1 - a)
    (add_sub_cancel a 1))
  have heL : s * a ∈ L := L.mul_mem_left s haL
  have hreL : r * (s * a) ∈ L := L.mul_mem_left r heL
  have herL : s * a * r ∈ L := by
    have := NIExchangeQD.mul_sub_mul_mem hni hL he r
    simpa using L.add_mem this hreL
  apply hr
  have : r = (s * a + t * (1 - a)) * r := by rw [hst, one_mul]
  rw [this, add_mul, mul_assoc t]
  exact L.add_mem herL (L.mul_mem_left t h1a)

/-- Mirror of **T_100963** (`0:33 ∧ 0:47 ⟹ 3:96`), by applying `T_100963` to `Rᵐᵒᵖ`. -/
theorem T_100963_mirror : P_33 R ∧ P_47 R → P_96.right R := fun ⟨hni, hex⟩ =>
  (RingProperty.right_iff_left_op R).mpr (T_100963 ⟨P_33.symmetric hni, P_47.symmetric hex⟩)

end DartLean
