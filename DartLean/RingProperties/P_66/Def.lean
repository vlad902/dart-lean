module

public import DartLean.RingProperty
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

@[dart_property]
def P_66 : RingProperty where
  toPred R := IsPrincipalIdealRing R
  well_defined φ _ := IsPrincipalIdealRing.of_surjective φ.toRingHom φ.surjective

section

universe v w

/-- `P_66` (principal ideal ring) is invariant under `ULift`. -/
theorem P_66.ulift_iff : RingPropertyULifts.{v, w} P_66 P_66 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : IsPrincipalIdealRing (ULift.{w} R) := h
    have hsurj : Function.Surjective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.surjective
    exact IsPrincipalIdealRing.of_surjective ULift.ringEquiv.toRingHom hsurj
  · intro h
    have h' : IsPrincipalIdealRing R := h
    have hsurj : Function.Surjective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.surjective
    exact IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm.toRingHom hsurj

end

end DartLean
