module

public import DartLean.RingProperties.P_67.Def

@[expose] public section

namespace DartLean

@[dart_property]
def P_68 : RingProperty where
  toPred R := IsDomain R ∧ IsBezout R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨φ.isDomain_iff.mp h1, IsBezout.of_bijective φ.toRingHom φ.bijective⟩

section

universe v w

/-- `P_68` (Bezout domain) is invariant under `ULift`. -/
theorem P_68.ulift_iff : RingPropertyULifts.{v, w} P_68 P_68 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    have hbij : Function.Bijective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.bijective
    exact ⟨ULift.ringEquiv.isDomain_iff.mp h1, IsBezout.of_bijective ULift.ringEquiv.toRingHom hbij⟩
  · rintro ⟨h1, h2⟩
    have hbij : Function.Bijective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.bijective
    exact ⟨ULift.ringEquiv.isDomain_iff.mpr h1,
      IsBezout.of_bijective ULift.ringEquiv.symm.toRingHom hbij⟩

end

end DartLean
