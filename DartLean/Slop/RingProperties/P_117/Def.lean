module

public import DartLean.RingProperty
public import MathlibPRs.PR26218.RingTheory.CohenMacaulay.Basic
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

/-- DART `PROP_000117` ("Cohen-Macaulay"): *a Noetherian ring whose localizations at primes all
have depth equal to their Krull dimension*.

The definition is transcribed literally against `IsCohenMacaulayRing` (mathlib PR #26218,
`MathlibPRs/PR26218/RingTheory/CohenMacaulay/Basic.lean`), which is *itself* stated as "the
localization at every prime `IsCohenMacaulayLocalRing`", i.e. `ringKrullDim = depth` at every
prime — matching DART's wording almost verbatim. `IsNoetherianRing R` is the one conjunct DART's
English adds that `IsCohenMacaulayRing` doesn't already bundle.

`commutative_only`/`symmetric` are both `true` in DART, so this is a
`SymmetricRingProperty.ofCommRingProperty`, transported via `isNoetherianRing_of_ringEquiv`
(Mathlib) and `isCohenMacaulayRing_of_ringEquiv` (PR #26218). -/
@[dart_property]
def P_117 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsNoetherianRing R ∧ IsCohenMacaulayRing R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hnoeth, hCM⟩ := h
    exact ⟨isNoetherianRing_of_ringEquiv R φ, isCohenMacaulayRing_of_ringEquiv φ⟩)

section

universe v w

theorem P_117.ulift_iff : RingPropertyULifts.{v, w} P_117 P_117 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hnoeth, hCM⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have := hnoeth; have := hCM
    exact ⟨hcommR, isNoetherianRing_of_ringEquiv (ULift.{w} R) ULift.ringEquiv,
      isCohenMacaulayRing_of_ringEquiv ULift.ringEquiv⟩
  · rintro ⟨hcomm, hnoeth, hCM⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have := hnoeth; have := hCM
    exact ⟨hcommU, isNoetherianRing_of_ringEquiv R ULift.ringEquiv.symm,
      isCohenMacaulayRing_of_ringEquiv ULift.ringEquiv.symm⟩

end

end DartLean
