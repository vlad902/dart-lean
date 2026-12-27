module

public import DartLean.RingProperty
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

-- TODO Should be unified with 115, this should live upstream?
theorem IsRegularLocalRing.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [IsRegularLocalRing R] (φ : R ≃+* S) : IsRegularLocalRing S where
  __ := (inferInstance : IsLocalRing S)
  __ := isNoetherianRing_of_ringEquiv R φ
  spanFinrank_maximalIdeal := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal φ, Ideal.spanFinrank_map_eq_of_ringEquiv φ,
      IsRegularLocalRing.spanFinrank_maximalIdeal, RingEquiv.ringKrullDim φ]

@[dart_property]
def P_116 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsRegularRing R)
  (fun {R S} _ _ φ hreg ↦ by
    have := isNoetherianRing_of_ringEquiv R φ
    refine ⟨fun q _↦ ?_⟩
    have : (Ideal.comap (φ : R →+* S) q).IsPrime := Ideal.comap_isPrime q (φ : R →+* S)
    let e : Localization.AtPrime (Ideal.comap (φ : R →+* S) q) ≃+* Localization.AtPrime q :=
      IsLocalization.ringEquivOfRingEquiv
        (Localization.AtPrime (Ideal.comap (φ : R →+* S) q)) (Localization.AtPrime q) φ
        (RingEquiv.map_primeCompl_comap_eq φ q)
    exact IsRegularLocalRing.of_ringEquiv e)

section

universe v w


theorem P_116_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hreg : IsRegularRing R) : IsRegularRing S := by
  have := isNoetherianRing_of_ringEquiv R φ
  refine ⟨fun q _ ↦ ?_⟩
  have : (Ideal.comap (φ : R →+* S) q).IsPrime := Ideal.comap_isPrime q (φ : R →+* S)
  let e : Localization.AtPrime (Ideal.comap (φ : R →+* S) q) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (Ideal.comap (φ : R →+* S) q)) (Localization.AtPrime q) φ
      (RingEquiv.map_primeCompl_comap_eq φ q)
  exact IsRegularLocalRing.of_ringEquiv e

theorem P_116.ulift_iff : RingPropertyULifts.{v, w} P_116 P_116 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P_116_transfer ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P_116_transfer ULift.ringEquiv.symm hpred⟩

end

end DartLean
