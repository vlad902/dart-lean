module

public import DartLean.Slop.RingProperties.P_130.KrullPolynomial
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace DartLean

open KrullPoly

/-! # `RING_000069`: `ℤ_{(2)}`

DART's `RING_000069` is $\mathbb Z_{(2)}$, the localization of $\mathbb Z$ at the prime ideal
$(2)$. It is the standard example of a rank-`1` discrete valuation ring (a local PID that is not
a field), and — being a localization, not a completion — it is countable and *not* complete.
-/

/-- The prime ideal `(2) ⊆ ℤ`. An `abbrev`, not a `def`, so that instance search unifies it with
`Ideal.span {2}` in the general `isDiscreteValuationRing_atPrime_span_singleton` lemma below. -/
abbrev m_69 : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance m_69_isPrime : m_69.IsPrime := by
  rw [m_69, Ideal.span_singleton_prime (by norm_num)]
  exact Int.prime_two

/-- DART's `RING_000069`: `ℤ_{(2)}`, the localization of `ℤ` at the prime ideal `(2)`. -/
@[implicit_reducible]
noncomputable def R_69 := Localization.AtPrime m_69

noncomputable instance : CommRing R_69 := by unfold R_69; infer_instance
noncomputable instance : Algebra ℤ R_69 := by unfold R_69; infer_instance
instance : IsLocalization.AtPrime R_69 m_69 := by unfold R_69; infer_instance
instance : IsLocalRing R_69 := by unfold R_69; infer_instance

instance R_69_isDomain : IsDomain R_69 :=
  IsLocalization.isDomain_localization m_69.primeCompl_le_nonZeroDivisors

/-- Localizing the Noetherian domain `ℤ` at the prime element `2` gives a discrete valuation
ring — the general fact `isDiscreteValuationRing_atPrime_span_singleton` specialized to `ℤ`. -/
instance R_69_isDiscreteValuationRing : IsDiscreteValuationRing R_69 :=
  isDiscreteValuationRing_atPrime_span_singleton (R := ℤ) (p := 2) (by norm_num)

theorem R_69_algebraMap_injective : Function.Injective (algebraMap ℤ R_69) :=
  IsLocalization.injective R_69 m_69.primeCompl_le_nonZeroDivisors

instance R_69_infinite : Infinite R_69 :=
  Infinite.of_injective _ R_69_algebraMap_injective

instance R_69_countable : Countable R_69 :=
  Function.Surjective.countable
    (f := fun p : ℤ × m_69.primeCompl ↦ IsLocalization.mk' R_69 p.1 p.2)
    fun z ↦ by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective m_69.primeCompl z
      exact ⟨p, hp⟩

attribute [dart_ring] R_69

end DartLean
