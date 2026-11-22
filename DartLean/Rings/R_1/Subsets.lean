module

public import DartLean.Rings.R_1.Def
public import DartLean.Ring
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_1_jacobson_eq : Ring.jacobson R_1 = ⊥ := by
  dsimp [R_1]
  rw [Ideal.ext_iff]
  by_contra! ⟨x, hx⟩
  rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · have : Ring.DimensionLEOne Int := inferInstance
    have (p : Int) (hp : Prime p) : p ∣ x := by
      have := @this.maximalOfPrime (Ideal.span {p}) (by simp [hp.ne_zero])
        (Ideal.isPrime_span_singleton_of_prime hp)
      simpa [Ideal.mem_span_singleton] using Ring.jacobson_le_of_isMaximal (Ideal.span {p}) hx₁
    obtain ⟨p, hp₁, hp₂⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have := this p (Nat.prime_iff_prime_int.mp hp₂)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by simpa)
    simp [this] at hx₂
  · simp [show x = 0 from hx₂] at hx₁

@[dart_ring_fact]
theorem R_1_units_eq : units R_1 = {1, -1} := by
  dsimp [R_1, units]
  ext x
  exact Int.isUnit_iff

@[dart_ring_fact]
theorem R_1_zeroDivisors_eq : zeroDivisors R_1 = {0} := by
  dsimp [R_1, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_1_idempotents_eq : idempotents R_1 = {0, 1} := by
  dsimp [R_1, idempotents]
  ext x
  simp

@[dart_ring_fact]
theorem R_1_nilpotents_eq : nilpotents R_1 = {0} := by
  dsimp [R_1, nilpotents]
  simp

end DartLean
