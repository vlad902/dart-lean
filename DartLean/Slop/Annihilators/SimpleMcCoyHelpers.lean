module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.RingProperties.P_2.Def

import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Zero-divisors in simple McCoy rings

For a ring `R` write `l(x) = {s : s x = 0}` and `Z_r = {x : l(x) ≠ 0}` (the *right*
zero-divisors, `0` included).

* `SimpleMcCoy.exists_common_left_ann` — two elements, left-handed: in a simple
  left McCoy ring (`P_156.left`), `Z_r` is closed under addition.  If `c x = 0`, `a y = 0`
  (`c, a ≠ 0`) and `l(x) ∩ l(y) = 0`, then `a x ≠ 0`; write `1 = ∑ⱼ pⱼ (a x) qⱼ` and put
  `Z = ∑ⱼ y pⱼ a Xʲ⁺¹`.  Since `a y = 0`, `Z² = 0`, so `f = c (1 - Z)` and `g = (1 + Z) x` satisfy
  `f g = c x = 0`.  A nonzero `r` with `r g = 0` has `r x = 0` and `r y pⱼ a x = 0`, hence
  `r y = ∑ⱼ r y pⱼ a x qⱼ = 0`, so `r ∈ l(x) ∩ l(y) = 0`.  Contradiction.
* `SimpleMcCoy.rightZeroDivisors` — `Z_r` as a right ideal-like set; `mem_rightZeroDivisors`.
-/

namespace DartLean

namespace SimpleMcCoy

open Polynomial

variable {R : Type*} [Ring R]

/-- In a simple left McCoy ring, two right zero-divisors have a common nonzero left annihilator;
in particular their sum is a right zero-divisor. -/
theorem exists_common_left_ann (hs : IsSimpleRing R) (hm : P_156.left R) {x y : R}
    (hx : ∃ c : R, c ≠ 0 ∧ c * x = 0) (hy : ∃ a : R, a ≠ 0 ∧ a * y = 0) :
    ∃ r : R, r ≠ 0 ∧ r * x = 0 ∧ r * y = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨a, ha, hay⟩ := hy
  have hax : a * x ≠ 0 := fun h => hne a ha h hay
  have hx0 : x ≠ 0 := fun h => hax (by simp [h])
  obtain ⟨k, p, q, hpq⟩ := SimpleRing.exists_sum_mul_mul_eq_one hax
  set Z : R[X] := ∑ j : Fin k, monomial ((j : ℕ) + 1) (y * p j * a) with hZ
  have hZZ : Z * Z = 0 := by
    rw [hZ, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [monomial_mul_monomial]
    have : y * p i * a * (y * p j * a) = 0 := by
      rw [show y * p i * a * (y * p j * a) = y * p i * (a * y) * p j * a by noncomm_ring, hay]
      simp
    rw [this, monomial_zero_right]
  have hZ0 : Z.coeff 0 = 0 := by
    rw [hZ, finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ => by rw [coeff_monomial]; simp
  have hZj : ∀ j : Fin k, Z.coeff ((j : ℕ) + 1) = y * p j * a := by
    intro j
    rw [hZ, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · exact absurd (Fin.ext (by omega)) hij
      · rfl
    · simp
  set f : R[X] := C c * (1 - Z) with hf
  set g : R[X] := (1 + Z) * C x with hg
  have hfg : f * g = 0 := by
    have : f * g = C c * C x - C c * (Z * Z) * C x := by
      rw [hf, hg]; noncomm_ring
    rw [this, hZZ, ← C_mul, hcx]; simp
  have hf0 : f ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp only [hf, coeff_C_mul, coeff_sub, AddMonoidAlgebra.coeff_one_zero, hZ0, sub_zero, mul_one,
      coeff_zero] at this
    exact hc this
  have hg0 : g ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp only [hg, coeff_mul_C, coeff_add, AddMonoidAlgebra.coeff_one_zero, hZ0, add_zero, one_mul,
      coeff_zero] at this
    exact hx0 this
  obtain ⟨r, hr, hrg⟩ := hm f g hf0 hg0 hfg
  have hcoef : ∀ n, r * (g.coeff n) = 0 := fun n => by
    have := congrArg (fun p => p.coeff n) hrg
    simpa only [coeff_C_mul, coeff_zero] using this
  have hrx : r * x = 0 := by
    have := hcoef 0
    simpa [hg, coeff_mul_C, hZ0] using this
  have hry : r * y = 0 := by
    have hj : ∀ j : Fin k, r * y * p j * a * x = 0 := fun j => by
      have := hcoef ((j : ℕ) + 1)
      simp only [hg, coeff_mul_C, coeff_add, coeff_one, hZj, Nat.add_one_ne_zero, ↓reduceIte,
        zero_add] at this
      simpa [mul_assoc] using this
    calc r * y = r * y * ∑ j, p j * (a * x) * q j := by rw [hpq, mul_one]
      _ = ∑ j, r * y * p j * a * x * q j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by noncomm_ring
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hj j, zero_mul]
  exact hne r hr hrx hry

/-- The right zero-divisors `Z_r = {x : ∃ c ≠ 0, c x = 0}`. -/
def RZ (R : Type*) [Ring R] : Set R := {x | ∃ c : R, c ≠ 0 ∧ c * x = 0}

theorem one_notMem_RZ : (1 : R) ∉ RZ R := by
  rintro ⟨c, hc, h⟩
  exact hc (by simpa using h)

/-- In a simple left McCoy ring `Z_r` is an additive subgroup closed under right multiplication. -/
theorem add_mem_RZ (hs : IsSimpleRing R) (hm : P_156.left R) {x y : R} (hx : x ∈ RZ R)
    (hy : y ∈ RZ R) : x + y ∈ RZ R := by
  obtain ⟨r, hr, hrx, hry⟩ := exists_common_left_ann hs hm hx hy
  exact ⟨r, hr, by rw [mul_add, hrx, hry, add_zero]⟩

theorem neg_mem_RZ {x : R} (hx : x ∈ RZ R) : -x ∈ RZ R := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [mul_neg, h, neg_zero]⟩

theorem mul_mem_RZ {x : R} (hx : x ∈ RZ R) (b : R) : x * b ∈ RZ R := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [← mul_assoc, h, zero_mul]⟩

theorem zero_mem_RZ [Nontrivial R] : (0 : R) ∈ RZ R := ⟨1, one_ne_zero, mul_zero _⟩

/-- An element outside `Z_r` has zero left annihilator. -/
theorem eq_zero_of_notMem_RZ {x : R} (hx : x ∉ RZ R) {c : R} (hc : c * x = 0) : c = 0 := by
  by_contra h
  exact hx ⟨c, h, hc⟩

theorem notMem_RZ_of_isUnit {x : R} (hx : IsUnit x) : x ∉ RZ R := by
  rintro ⟨c, hc, h⟩
  obtain ⟨u, rfl⟩ := hx
  exact hc (by simpa using congrArg (· * (↑u⁻¹ : R)) h)

/-- If `Z_r` is a two-sided ideal-like set (closed under `+`, `-`, both multiplications) in a
simple ring, then it is `{0}`. -/
theorem RZ_eq_zero (hs : IsSimpleRing R) (hadd : ∀ x y, x ∈ RZ R → y ∈ RZ R → x + y ∈ RZ R)
    (hleft : ∀ a x, x ∈ RZ R → a * x ∈ RZ R) {x : R} (hx : x ∈ RZ R) : x = 0 := by
  have : Nontrivial R := IsSimpleRing.instNontrivial
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' (RZ R) zero_mem_RZ (fun h1 h2 => hadd _ _ h1 h2)
    (fun h => neg_mem_RZ h) (fun h => hleft _ _ h) (fun h => mul_mem_RZ h _)
  have hI : ∀ z, z ∈ I ↔ z ∈ RZ R := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  rcases hs.simple.eq_bot_or_eq_top I with h | h
  · have : x ∈ I := (hI x).2 hx
    rw [h] at this
    exact this
  · exact absurd ((hI 1).1 (h ▸ trivial)) one_notMem_RZ

/-- **T_100960 core (left-handed).** Simple ∧ left McCoy ∧ left co-Hopfian ⟹ division ring. -/
theorem isDivisionRing_of_P_83_left (hs : IsSimpleRing R) (hm : P_156.left R)
    (h83 : P_83.left R) : IsDivisionRing R := by
  have : Nontrivial R := IsSimpleRing.instNontrivial
  have hunit : ∀ x, x ∉ RZ R → IsUnit x := fun x hx =>
    h83 x fun c hc => eq_zero_of_notMem_RZ hx hc
  have hleft : ∀ a z, z ∈ RZ R → a * z ∈ RZ R := by
    intro a z hz
    by_contra haz
    obtain ⟨u, hu⟩ := hunit _ haz
    set v : R := (↑u⁻¹ : R) * a with hv
    have hvz : v * z = 1 := by rw [hv, mul_assoc, ← hu, Units.inv_mul]
    have hvZ : v ∉ RZ R := fun h => one_notMem_RZ (hvz ▸ mul_mem_RZ h z)
    obtain ⟨w, hw⟩ := hunit v hvZ
    have : z = (↑w⁻¹ : R) := by
      calc z = (↑w⁻¹ : R) * (v * z) := by rw [← hw, ← mul_assoc, Units.inv_mul, one_mul]
        _ = _ := by rw [hvz, mul_one]
    exact notMem_RZ_of_isUnit (this ▸ (w⁻¹).isUnit) hz
  refine ⟨inferInstance, fun x hx => hunit x fun hxZ => hx ?_⟩
  exact RZ_eq_zero hs (fun x y => add_mem_RZ hs hm) hleft hxZ

end SimpleMcCoy

end DartLean
