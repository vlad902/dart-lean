module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Radicals.MSystem
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

universe u

namespace DartLean

namespace T_223

variable {R : Type u} [Ring R]

/-- A nonzero idempotent lies outside some minimal prime two-sided ideal.

Equivalently: the lower nilradical (the intersection of all minimal prime two-sided ideals)
contains no nonzero idempotent — which is the standard fact that the prime radical is a nil
ideal.  The prime-radical-is-nil half is `isNilpotent_of_mem_minimalPrimes`; a nilpotent
idempotent is `0` (`IsIdempotentElem.eq_zero_of_isNilpotent`). -/
theorem exists_isMinimalPrimeIdeal_notMem {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P ∧ e ∉ P := by
  by_contra hcon
  push Not at hcon
  exact he0 (IsIdempotentElem.eq_zero_of_isNilpotent he
    (isNilpotent_of_mem_minimalPrimes hcon))

end T_223

variable {R : Type u} [Ring R]

/-- DART `LOG_000223`: "ring is 2-primal ===> ring is Dedekind finite".

Both `P_34` (2-primal) and `P_41` (Dedekind finite) are `SymmetricRingProperty`s.

Given `a * b = 1`, put `u = 1 - b * a`.  Then `u` is idempotent, `a * u = 0` and
`u = (u * a) * b`.  For any minimal prime `P`, `(u * a) * (u * a) = u * (a * u) * a = 0 ∈ P`,
and 2-primality makes `P` completely prime, so `u * a ∈ P` and hence `u = (u * a) * b ∈ P`.
So `u` lies in every minimal prime, i.e. in the prime radical, which is nil — and a nil
idempotent is `0`, giving `b * a = 1`.  That last step is
`T_223.exists_isMinimalPrimeIdeal_notMem`, proved above from
`isNilpotent_of_mem_minimalPrimes`. -/
@[dart_ring_theorem]
theorem T_223 : P_34 R → P_41 R := by
  dsimp [P_34, P_41]
  intro h
  refine ⟨fun {a b} hab => ?_⟩
  have hba : (b * a) * (b * a) = b * a := by
    rw [mul_assoc, ← mul_assoc a b a, hab, one_mul]
  set u : R := 1 - b * a with hudef
  have hidem : IsIdempotentElem u := by
    change u * u = u
    rw [hudef]
    have hexp : (1 - b * a) * (1 - b * a) = 1 - b * a - b * a + (b * a) * (b * a) := by
      noncomm_ring
    rw [hexp, hba]
    abel
  have hau : a * u = 0 := by
    rw [hudef, mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  by_contra hne
  have hu0 : u ≠ 0 := by
    intro h0
    exact hne (by rw [hudef, sub_eq_zero] at h0; exact h0.symm)
  obtain ⟨P, hP, hnot⟩ := T_223.exists_isMinimalPrimeIdeal_notMem hidem hu0
  refine hnot ?_
  have hzero : (u * a) * (u * a) = 0 := by
    rw [mul_assoc, ← mul_assoc a u a, hau, zero_mul, mul_zero]
  have hmem : u * a ∈ P := by
    rcases (h P hP).mem_or_mem
      (show (u * a) * (u * a) ∈ P.asIdeal by rw [hzero]; exact P.zero_mem) with hc | hc <;>
      exact hc
  have hue : u = (u * a) * b := by rw [mul_assoc, hab, mul_one]
  rw [hue]
  exact TwoSidedIdeal.mul_mem_right _ _ _ hmem

end DartLean
