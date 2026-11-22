module

public import DartLean.Slop.Radicals.SemilocalRefutations
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

universe u

namespace DartLean

namespace AlmostDedekindDim

/-! # Dimension of almost Dedekind domains

* `krullDimLE_one_of_forall_dvr` — a domain whose localizations at maximal ideals are DVRs has
  Krull dimension `≤ 1` (Mathlib's `Ring.krullDimLE_of_isLocalization_maximal`);
* `ringKrullDim_eq_one_of_krullDimLE_one` — a domain of dimension `≤ 1` that is not a field has
  dimension exactly `1` (the argument of Mathlib's `IsPrincipalIdealRing.ringKrullDim_eq_one`);
* `finite_maximal_of_P_24` — a commutative semilocal ring has finitely many maximal ideals.
-/

variable {A : Type u} [CommRing A]

/-- A domain whose localizations at all maximal ideals are DVRs has Krull dimension `≤ 1`.
The hypothesis is spelled exactly as the second disjunct of `P_153`. -/
theorem krullDimLE_one_of_forall_dvr [IsDomain A]
    (hloc : ∀ (𝔪 : Ideal A) (hm : 𝔪.IsMaximal),
      letI := hm.isPrime
      let : IsDomain (Localization.AtPrime 𝔪) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
      IsDiscreteValuationRing (Localization.AtPrime 𝔪)) :
    Ring.KrullDimLE 1 A :=
  Ring.krullDimLE_of_isLocalization_maximal (fun P _ => Localization.AtPrime P) fun P hP => by
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
    have := hloc P hP
    infer_instance

/-- A domain of Krull dimension `≤ 1` that is not a field has Krull dimension `1`. -/
theorem ringKrullDim_eq_one_of_krullDimLE_one [IsDomain A] [Ring.KrullDimLE 1 A]
    (h : ¬ IsField A) : ringKrullDim A = 1 := by
  apply eq_of_le_of_not_lt ?_ fun h' ↦ h ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim A ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-- A commutative semilocal ring has finitely many maximal ideals. -/
theorem finite_maximal_of_P_24 (h : P_24 A) : {I : Ideal A | I.IsMaximal}.Finite := by
  by_contra hinf
  exact SemilocalRefute.not_P_24_of_infinite_maximal hinf h

end AlmostDedekindDim

end DartLean
