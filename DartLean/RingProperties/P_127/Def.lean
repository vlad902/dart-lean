module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import DartLean.RingProperty
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

@[dart_property]
def P_127 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ IsIntegrallyClosed R)
  (fun φ ⟨h₁, _⟩ ↦ ⟨φ.isDomain_iff.mp h₁, IsIntegrallyClosed.of_equiv φ⟩)

section

universe v w


/-- Heterogeneous version of `P_127`'s `well_defined`, at the `pred`/conjunct level (i.e. once
`R`, `S` are already known `CommRing`s) -- reused by `P_126` (Schreier domain), whose own
predicate has `P_127 R` as a conjunct. -/
theorem P_127_pred_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsDomain R ∧ IsIntegrallyClosed R) : IsDomain S ∧ IsIntegrallyClosed S := by
  have := h.2
  exact ⟨φ.isDomain_iff.mp h.1, IsIntegrallyClosed.of_equiv φ⟩

theorem P_127_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : P_127 R) : P_127 S := by
  obtain ⟨hcomm, hpred⟩ := h
  exact ⟨φ.toMulEquiv.surjective.isMulCommutative, P_127_pred_transfer φ hpred⟩

theorem P_127.ulift_iff : RingPropertyULifts.{v, w} P_127 P_127 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P_127_pred_transfer ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P_127_pred_transfer ULift.ringEquiv.symm hpred⟩

end

end DartLean
