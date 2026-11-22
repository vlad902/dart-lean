module

public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_36_units_eq : units R_36 = {1, -1} := by
  ext p
  constructor
  · intro hp
    have hp' : IsUnit p := hp
    obtain ⟨u, rfl⟩ := hp'
    have hu : IsUnit (u.val : R_36).val := (u.isUnit).map (Subring.subtype R_36)
    have hv : IsUnit (((u⁻¹ : R_36ˣ) : R_36)).val := ((u⁻¹).isUnit).map (Subring.subtype R_36)
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
    obtain ⟨s, -, hs⟩ := Polynomial.isUnit_iff.mp hv
    obtain ⟨n, hn⟩ := (u.val : R_36).property
    obtain ⟨m, hm⟩ := ((u⁻¹ : R_36ˣ) : R_36).property
    have hrn : r = (n : ℚ) := by rw [← hr] at hn; simpa using hn
    have hsm : s = (m : ℚ) := by rw [← hs] at hm; simpa using hm
    have hmul : (u.val : R_36).val * ((u⁻¹ : R_36ˣ) : R_36).val = 1 := by
      exact congrArg Subtype.val u.mul_inv
    rw [← hr, ← hs] at hmul
    have h1 : r * s = 1 :=
      Polynomial.C_injective (by rw [Polynomial.C_mul, map_one]; exact hmul)
    rw [hrn, hsm] at h1
    have h2 : n * m = 1 := by exact_mod_cast h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
    · left
      refine Subtype.ext ?_
      rw [← hr, hrn, h]; simp
    · right
      refine Subtype.ext ?_
      rw [← hr, hrn, h]; simp
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

end DartLean
