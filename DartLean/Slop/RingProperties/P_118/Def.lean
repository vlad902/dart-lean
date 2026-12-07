module

public import DartLean.RingProperty
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`
public import TauCeti.RingTheory.Localization.Normal

@[expose] public section

namespace DartLean

/-- DART's `PROP_000118`, "normal" (`commutative_only`): a commutative ring `R` such that the
localization `R_p` is an integrally closed domain for every prime `p` (Stacks
[037B](https://stacks.math.columbia.edu/tag/037B)).

**A normal ring need not be a domain**, and this is the whole point of the property: `ℤ × ℤ` is
normal (both localizations at primes are localizations of `ℤ`) but has zero divisors. An earlier
version of this file defined `P_118` as `IsDomain R ∧ IsIntegrallyClosed R` on the grounds that
"integral closedness is a local property, so this is equivalent to `R` being an integrally closed
domain". That reasoning is wrong — locality of integral closedness says nothing about `R` itself
being a domain — and it made `P_118` *literally identical* to `P_127` ("normal domain"), which
collapsed `LOG_000326` ("normal domain ⟺ domain AND normal") to a tautology and would have made
`LOG_000329` ("commutative AND von Neumann regular ⟹ normal") **false**: a commutative von
Neumann regular ring such as `𝔽₂ × 𝔽₂` is normal but is not a domain.

The condition is spelled out directly over `Localization.AtPrime`. -/
@[dart_property]
def P_118 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∀ (p : Ideal R) [p.IsPrime],
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
  (fun {_ _} _ _ φ h ↦ RingEquiv.forall_isDomain_and_isIntegrallyClosed φ h)

section

universe v w

/-- `P_118` is the un-named normality predicate `∀ p, IsDomain R_p ∧ IsIntegrallyClosed R_p`. -/
theorem P_118_iff (R : Type*) [CommRing R] :
    P_118 R ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

theorem P_118.ulift_iff : RingPropertyULifts.{v, w} P_118 P_118 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, RingEquiv.forall_isDomain_and_isIntegrallyClosed ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, RingEquiv.forall_isDomain_and_isIntegrallyClosed ULift.ringEquiv.symm hpred⟩

end

end DartLean
