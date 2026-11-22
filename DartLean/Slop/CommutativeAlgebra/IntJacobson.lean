module

public import DartLean.Rings.R_1.Subsets
public import Mathlib.RingTheory.Jacobson.Ring

/-! # `ℤ` is a Jacobson ring

`Int.instIsJacobsonRing`, the `IsJacobsonRing ℤ` instance, proved from `R_1_jacobson_eq` and the
fact that nonzero primes of `ℤ` are maximal.
-/

@[expose] public section

namespace DartLean

/-- `ℤ` is a Jacobson ring: the zero ideal is the intersection of all maximal ideals
(`R_1_jacobson_eq`, the infinitude of primes), and every nonzero prime ideal is maximal (`ℤ` is a
PID), hence equal to its own Jacobson radical. -/
instance Int.instIsJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | hne
  · rw [Ideal.jacobson_bot]; exact R_1_jacobson_eq
  · have : P.IsMaximal := IsPrime.to_maximal_ideal hne
    exact Ideal.jacobson_eq_self_of_isMaximal

end DartLean
