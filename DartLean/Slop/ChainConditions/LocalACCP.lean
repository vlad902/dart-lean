module

public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

/-! # Divisibility by a fixed nonunit under ACC on principal ideals -/

namespace DartLean.LocalACCP

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Every subset on which a fixed nonunit acts surjectively consists of zero. -/
theorem eq_zero_of_mul_surj (hacc : P_88.left R) {a : R} (ha : ¬ IsUnit a)
    {S : Set R} (hS : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, a * y = x) {x : R} (hx : x ∈ S) :
    x = 0 := by
  let f (z : R) : {I : Ideal R // I.IsPrincipal} :=
    ⟨Ideal.span {z}, ⟨z, rfl⟩⟩
  have hwf : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  have hw : WellFounded (fun x y : R => f y < f x) := InvImage.wf f hwf
  induction x using hw.induction with
  | h x ih =>
    by_contra hx0
    obtain ⟨y, hy, rfl⟩ := hS x hx hx0
    have hle : Ideal.span {a * y} ≤ Ideal.span {y} :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hlt : Ideal.span {a * y} < Ideal.span {y} := lt_of_le_not_ge hle fun hge => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hge (Ideal.mem_span_singleton_self y))
      have hbu : IsUnit (1 - b * a) := isUnit_one_sub_self_of_mem_nonunits (b * a) <|
        (mem_maximalIdeal _).mp ((maximalIdeal R).mul_mem_left b ((mem_maximalIdeal _).mpr ha))
      have hby : (1 - b * a) * y = 0 := by rw [sub_mul, one_mul, mul_assoc, hb, sub_self]
      have hy0 : y = 0 := hbu.mul_left_cancel (by simpa only [mul_zero] using hby)
      exact hx0 (by rw [hy0, mul_zero])
    exact hx0 (by rw [ih y hlt hy, mul_zero])

end DartLean.LocalACCP
