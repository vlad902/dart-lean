module

public import DartLean.RingProperty
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

@[dart_property]
def P_65 : RingProperty where
  toPred R := IsDomain R ∧ IsPrincipalIdealRing R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨φ.isDomain_iff.mp h1, IsPrincipalIdealRing.of_surjective φ.toRingHom φ.surjective⟩

section

universe v w

/-- `P_65` (PID domain) is invariant under `ULift`. -/
theorem P_65.ulift_iff : RingPropertyULifts.{v, w} P_65 P_65 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mp h1,
      IsPrincipalIdealRing.of_surjective ULift.ringEquiv.toRingHom ULift.ringEquiv.surjective⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mpr h1,
      IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm.toRingHom
        ULift.ringEquiv.symm.surjective⟩

end

end DartLean
