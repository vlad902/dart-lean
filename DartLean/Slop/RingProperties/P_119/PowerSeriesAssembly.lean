module

public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.Completion.CompleteFiltration
public import DartLean.Slop.RingProperties.P_119.CompleteP1
public import DartLean.Slop.PowerSeries.OhmIntegral

@[expose] public section

/-! # The completion form of `MP_14 P_119`, conditional on the coefficient condition

`MP_14_P_119_iff` reduces `MP_14 P_119` ("analytically normal passes from `R` to `R⟦X⟧`") to: for
every local ring `R` with normal completion `Â = AdicCompletion 𝔪 R`, the ring `Â⟦X⟧` is normal.
This file assembles that statement from the available pieces, keeping one analytic input as a
hypothesis:

1. `IsNormalRing.isDomain_of_isLocalRing`, `IsNormalRing.isIntegrallyClosed_of_isLocalRing`: a
   normal local ring is a domain and integrally closed, since it is its own localization at `𝔪`.
2. `isNormalRing_of_isIntegrallyClosed`: an integrally closed domain is a normal ring, since its
   localizations are integrally closed domains.
3. `isIntegrallyClosed_powerSeries_of_isLocalFiltComplete`: for an integrally closed local domain
   `A` complete along a filtration, `p1_of_isLocalFiltComplete` supplies condition
   `(P₁)` of D. F. Anderson, D. E. Dobbs, M. Roitman, "When is a power series ring n-root
   closed?", J. Pure Appl. Algebra 114 (1997) 111–131 (cf. Question 2.6 and Theorem 2.5 there),
   and Ohm's criterion (J. Ohm, "Some counterexamples related to integral closure in `D[[x]]`",
   Trans. Amer. Math. Soc. 122 (1966) 321–333, Theorem 3.2), packaged as
   `isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition`, turns `(P₁)` plus
   `PowerSeriesMaxIdealCoeffCondition` into `IsIntegrallyClosed A⟦X⟧`.
4. `isNormalRing_powerSeries_adicCompletion_of_coeffCondition`: `Â` normal ⟹ `Â⟦X⟧` normal,
   assuming that every complete integrally closed local domain satisfies
   `PowerSeriesMaxIdealCoeffCondition` (see `CompleteQ26.lean`/`CompleteQ26Finite.lean`).
   `MP_14_P_119` itself is in `P_119/Meta.lean` (this file must not import `Meta.lean`). -/

universe u

namespace DartLean

open PowerSeries IsLocalRing

section NormalLocal

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- A local ring is its own localization at the maximal ideal. -/
noncomputable def ringEquivLocalizationAtMaximalIdeal :
    A ≃+* Localization.AtPrime (maximalIdeal A) :=
  (IsLocalization.atUnits A (maximalIdeal A).primeCompl
    (S := Localization.AtPrime (maximalIdeal A)) fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv

/-- A normal local ring is a domain. -/
theorem IsNormalRing.isDomain_of_isLocalRing (h : IsNormalRing A) : IsDomain A :=
  ringEquivLocalizationAtMaximalIdeal.isDomain_iff.mpr (h _ inferInstance).1

/-- A normal local ring is integrally closed. -/
theorem IsNormalRing.isIntegrallyClosed_of_isLocalRing (h : IsNormalRing A) :
    IsIntegrallyClosed A :=
  have := (h _ (maximalIdeal.isMaximal A).isPrime).2
  IsIntegrallyClosed.of_equiv ringEquivLocalizationAtMaximalIdeal.symm

end NormalLocal

/-- An integrally closed domain is a normal ring: each localization at a prime is again an
integrally closed domain. -/
theorem isNormalRing_of_isIntegrallyClosed (B : Type u) [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] : IsNormalRing B := fun p _ ↦
  ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors⟩

/-- **`A⟦X⟧` is integrally closed** for an integrally closed local domain `A` complete along a
filtration `K` (`IsLocalFiltComplete A K`), provided `PowerSeriesMaxIdealCoeffCondition` holds.
Condition `(P₁)` of Anderson–Dobbs–Roitman (J. Pure Appl. Algebra 114 (1997) 111–131) is
discharged by `p1_of_isLocalFiltComplete`, and the rest is Ohm's Theorem 3.2
(Trans. Amer. Math. Soc. 122 (1966) 321–333) via
`isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition`. -/
theorem isIntegrallyClosed_powerSeries_of_isLocalFiltComplete {A : Type*} [CommRing A]
    [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] {K : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A K) (hcond : PowerSeriesMaxIdealCoeffCondition A (FractionRing A)) :
    IsIntegrallyClosed A⟦X⟧ :=
  isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition
    (fun _ _ hb hab ↦ p1_of_isLocalFiltComplete hK hb hab) hcond

/-- **The completion form of `MP_14 P_119`, conditional on the coefficient condition.** For a local
ring `R` with normal completion `Â = AdicCompletion 𝔪 R`, `Â⟦X⟧` is normal, provided every complete
integrally closed local domain satisfies `PowerSeriesMaxIdealCoeffCondition`. Combined
with `MP_14_P_119_iff` this gives `MP_14 P_119` (see `P_119/Meta.lean`). -/
theorem isNormalRing_powerSeries_adicCompletion_of_coeffCondition
    (h : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
      (K : ℕ → Ideal A), IsLocalFiltComplete A K →
      PowerSeriesMaxIdealCoeffCondition A (FractionRing A))
    (R : Type u) [CommRing R] [IsLocalRing R]
    (hnorm : IsNormalRing (AdicCompletion (maximalIdeal R) R)) :
    IsNormalRing (AdicCompletion (maximalIdeal R) R)⟦X⟧ := by
  have := hnorm.isDomain_of_isLocalRing
  have := hnorm.isIntegrallyClosed_of_isLocalRing
  have hK := isFiltComplete_adicCompletion_maximalIdeal (R := R)
  have := isIntegrallyClosed_powerSeries_of_isLocalFiltComplete hK (h _ _ hK)
  exact isNormalRing_of_isIntegrallyClosed _

end DartLean
