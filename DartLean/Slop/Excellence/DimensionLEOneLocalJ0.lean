module

public import DartLean.Slop.RingProperties.P_142.Def

@[expose] public section

universe u

namespace DartLean

/-! # Local rings of a one-dimensional domain are J-0

A domain `A` has its generic point `(0)` in the regular locus: `A_(0)` is the fraction field, and a
field is a regular local ring (`isRegularLocalRing_atPrime_bot`).  If `A` is moreover **local of
dimension `≤ 1`**, the generic point is *open*: for any nonzero `x` in the maximal ideal,
`D(x) = {(0)}`, since a nonzero prime is maximal, hence equal to the maximal ideal, hence contains
`x` (if the maximal ideal is `0`, `Spec A` is the single generic point).  So a local domain of
dimension `≤ 1` is J-0 (`P_142_of_isLocalRing_of_dimensionLEOne`), with no Noetherian hypothesis,
and consequently **every localization at a prime of a domain of dimension `≤ 1` is J-0**
(`P_142_localization_of_dimensionLEOne`).

This is the local half of refuting `MP_11 P_142`: a one-dimensional domain whose singular locus is
dense (DART's `RING_000131`) is locally J-0 but not J-0. -/

/-- The generic point of a domain is a regular point: `A_(0)` is the fraction field of `A`. -/
theorem isRegularLocalRing_atPrime_bot (A : Type*) [CommRing A] [IsDomain A] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A)) := by
  have : IsLocalization (nonZeroDivisors A) (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A)
      (Localization.AtPrime (⊥ : Ideal A))).toRingEquiv

/-- **A local domain of dimension `≤ 1` is J-0**: its generic point is open and regular. -/
theorem P_142_of_isLocalRing_of_dimensionLEOne (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [Ring.DimensionLEOne A] : P_142 A := by
  refine ⟨inferInstance, ?_⟩
  change ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus A
  have hgen : ∀ q : PrimeSpectrum A, q.asIdeal = ⊥ → q ∈ regularLocus A := by
    rintro ⟨q, hq⟩ (rfl : q = ⊥)
    exact isRegularLocalRing_atPrime_bot A
  let g : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  by_cases hx : ∃ x ∈ IsLocalRing.maximalIdeal A, x ≠ 0
  · obtain ⟨x, hxm, hx0⟩ := hx
    refine ⟨PrimeSpectrum.basicOpen x, (PrimeSpectrum.basicOpen x).isOpen, ⟨g, ?_⟩, ?_⟩
    · simpa [g] using hx0
    · intro q hq
      refine hgen q (by_contra fun hne => ?_)
      have hmax := q.isPrime.isMaximal hne
      exact hq (IsLocalRing.eq_maximalIdeal hmax ▸ hxm)
  · push Not at hx
    refine ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun q _ => hgen q ?_⟩
    exact eq_bot_iff.mpr fun y hy => hx y (IsLocalRing.le_maximalIdeal q.isPrime.ne_top hy)

/-- **Every localization at a prime of a domain of dimension `≤ 1` is J-0.** -/
theorem P_142_localization_of_dimensionLEOne (R : Type u) [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] (𝔭 : Ideal R) [𝔭.IsPrime] :
    P_142 (Localization.AtPrime 𝔭) := by
  have : Ring.DimensionLEOne (Localization.AtPrime 𝔭) :=
    Ring.DimensionLEOne.localization _ 𝔭.primeCompl_le_nonZeroDivisors
  exact P_142_of_isLocalRing_of_dimensionLEOne _

end DartLean
