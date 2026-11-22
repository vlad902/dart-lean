module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

open Polynomial

namespace DartLean

/-! # Integral extensions and the Jacobson radical

Ring-agnostic lemmas used by the `PROP_000006` (semiprimitive) proof for `RING_000033`, the
algebraic integers.
-/


theorem exists_ne_zero_mem_span_of_isIntegral {A B : Type*} [CommRing A] [Nontrivial A]
    [CommRing B] [IsDomain B] [Algebra A B] {x : B} (hx0 : x ≠ 0) (hx : IsIntegral A x) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A B a ∈ Ideal.span {x} := by
  obtain ⟨p, hmonic, hroot⟩ := hx
  have hp0 : p ≠ 0 := hmonic.ne_zero
  set m := p.rootMultiplicity 0 with hm
  set q := p /ₘ (X - C (0 : A)) ^ m with hqdef
  have hpq : (X - C (0 : A)) ^ m * q = p := pow_mul_divByMonic_rootMultiplicity_eq p 0
  have hq0 : q.eval 0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hp0
  have hqc : q.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hq0
  have hroot' : Polynomial.aeval x q = 0 := by
    have h1 : Polynomial.aeval x ((X - C (0 : A)) ^ m * q) = 0 := by rw [hpq]; exact hroot
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
    · exact h
  refine ⟨q.coeff 0, hqc, ?_⟩
  have hsplit : X * q.divX + C (q.coeff 0) = q := X_mul_divX_add q
  have hthis := congrArg (Polynomial.aeval x) hsplit
  rw [map_add, map_mul, aeval_X, aeval_C, hroot'] at hthis
  have hval : (algebraMap A B) (q.coeff 0) = x * (-(Polynomial.aeval x q.divX)) := by
    linear_combination hthis
  rw [hval, Ideal.mem_span_singleton]
  exact ⟨_, rfl⟩

theorem jacobson_eq_bot_of_isIntegral_int (S : Type) [CommRing S] [IsDomain S] [Algebra ℤ S]
    [Algebra.IsIntegral ℤ S] (hinj : Function.Injective (algebraMap ℤ S)) :
    Ring.jacobson S = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  obtain ⟨a, ha0, hmem⟩ :=
    exists_ne_zero_mem_span_of_isIntegral hx0 (Algebra.IsIntegral.isIntegral (R := ℤ) x)
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
  have hPprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hPmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hPprime.irreducible
  obtain ⟨Q, hQmax, hQcomap⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := ℤ) (S := S) (Ideal.span {(p : ℤ)})
      (by
        intro n hn
        rw [RingHom.mem_ker] at hn
        have hn0 : n = 0 := hinj (by simpa using hn)
        subst hn0
        exact Ideal.zero_mem _)
  have hxQ : x ∈ Q := Ring.jacobson_le_of_isMaximal Q hx
  have haQ : algebraMap ℤ S a ∈ Q := by
    have : Ideal.span {x} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hxQ
    exact this hmem
  have haP : a ∈ Ideal.span {(p : ℤ)} := by rw [← hQcomap]; exact haQ
  rw [Ideal.mem_span_singleton] at haP
  have hle : (p : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.mpr ha0) ((dvd_abs _ _).mpr haP)
  have : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
  omega

end DartLean
