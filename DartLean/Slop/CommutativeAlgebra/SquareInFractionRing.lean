module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

open Polynomial

namespace DartLean

/-! # Non-squares survive passage to the fraction field

A square root of `a ∈ R` in `Frac R` is integral over `R` (it kills the monic `X ^ 2 - C a`), so
when `R` is integrally closed it already lies in `R`.  This is the standard "rational root"
argument, and it is what makes `2` a non-square in `ℚ` (`R = ℤ`) and in `ℚ(x)` (`R = ℚ[x]`),
the two DART reasons behind `RING_000002`/`RING_000101` failing `PROP_000059` (Pythagorean). -/

/-- If `a` is not a square in an integrally closed domain `R`, it is not a square in the
fraction field of `R` either. -/
theorem ne_mul_self_of_isFractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {a : R}
    (ha : ∀ b : R, a ≠ b * b) (z : K) : algebraMap R K a ≠ z * z := by
  intro hz
  have hint : IsIntegral R z := by
    refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, ?_⟩
    simp [← hz, sq]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ha b ?_
  have hmap : algebraMap R K a = algebraMap R K (b * b) := by rw [map_mul, hb, hz]
  exact IsFractionRing.injective R K hmap

/-- `2` is not a square in `ℚ`: a square root would be an integer, and `n * n = 2` has no
integer solution. -/
theorem rat_mul_self_ne_two (q : ℚ) : q * q ≠ 2 := by
  have hnat : ∀ m : ℕ, m * m ≠ 2 := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m <;> simp_all
    · nlinarith
  have h : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
    intro n hn
    refine hnat n.natAbs ?_
    have := congrArg Int.natAbs hn.symm
    simpa [Int.natAbs_mul] using this
  have := ne_mul_self_of_isFractionRing (R := ℤ) (K := ℚ) (a := 2) h q
  simpa using fun hq => this hq.symm

end DartLean
