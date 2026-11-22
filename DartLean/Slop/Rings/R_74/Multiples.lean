module

public import DartLean.Slop.Rings.R_74.Def
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

@[expose] public section

open Quaternion

namespace DartLean

/-! # The two-sided ideals `n · R` of the Hurwitz order

Rational integers are central in any ring, so `n · R_74 = {n c : c ∈ R_74}` is a two-sided ideal
for every `n : ℤ`.  A membership test comes from the real part: every Hurwitz quaternion has
`2 · re ∈ ℤ`, so `m ∈ n · R_74` forces `n ∣ 2 m` in `ℤ`.  That is enough to see that `(3)` is
proper (`3 ∤ 2`) and that `3 ∉ (9)` (`9 ∤ 6`), which is all `PROP_000003` and `PROP_000016` need.
-/

/-- Twice the real part of a Hurwitz quaternion is a rational integer. -/
theorem R_74_two_re_int (x : R_74) : ∃ k : ℤ, 2 * (x : Quaternion ℚ).re = (k : ℚ) := by
  rcases x.property with ⟨a, b, c, d, hr, -, -, -⟩ | ⟨a, b, c, d, hr, -, -, -⟩
  · exact ⟨2 * a, by rw [hr]; push_cast; ring⟩
  · exact ⟨2 * a + 1, by rw [hr]; push_cast; ring⟩

/-- The two-sided ideal `n · R_74` of the Hurwitz order. -/
def R_74MulIdeal (n : ℤ) : TwoSidedIdeal R_74 :=
  TwoSidedIdeal.mk' {z : R_74 | ∃ c : R_74, z = (n : R_74) * c} ⟨0, by rw [mul_zero]⟩
    (fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, mul_add]⟩)
    (fun ⟨a, ha⟩ => ⟨-a, by rw [ha, mul_neg]⟩)
    (fun {x _} ⟨c, hc⟩ =>
      ⟨x * c, by rw [hc, ← mul_assoc, (Int.cast_commute n x).symm.eq, mul_assoc]⟩)
    (fun {_ y} ⟨c, hc⟩ => ⟨c * y, by rw [hc, mul_assoc]⟩)

theorem mem_R_74MulIdeal {n : ℤ} {z : R_74} :
    z ∈ R_74MulIdeal n ↔ ∃ c : R_74, z = (n : R_74) * c := by
  simp only [R_74MulIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

/-- If the integer `m` lies in `n · R_74`, then `n ∣ 2 m` in `ℤ`. -/
theorem dvd_two_mul_of_intCast_mem_R_74MulIdeal {n m : ℤ}
    (h : ((m : R_74)) ∈ R_74MulIdeal n) : n ∣ 2 * m := by
  obtain ⟨c, hc⟩ := mem_R_74MulIdeal.mp h
  obtain ⟨k, hk⟩ := R_74_two_re_int c
  have hq : ((m : ℤ) : Quaternion ℚ) = (n : Quaternion ℚ) * (c : Quaternion ℚ) := by
    have := congrArg (fun z : R_74 => (z : Quaternion ℚ)) hc
    push_cast at this ⊢
    exact this
  have hre : (m : ℚ) = (n : ℚ) * (c : Quaternion ℚ).re := by
    have := congrArg QuaternionAlgebra.re hq
    simpa [Quaternion.re_mul] using this
  refine ⟨k, ?_⟩
  have : (2 * m : ℚ) = (n : ℚ) * (k : ℚ) := by
    rw [← hk, hre]; ring
  exact_mod_cast this

theorem R_74MulIdeal_ne_top {n : ℤ} (hn : ¬ n ∣ 2) : R_74MulIdeal n ≠ ⊤ := by
  intro h
  refine hn ?_
  have h1 : ((1 : ℤ) : R_74) ∈ R_74MulIdeal n := h ▸ TwoSidedIdeal.mem_top _
  simpa using dvd_two_mul_of_intCast_mem_R_74MulIdeal h1

end DartLean
