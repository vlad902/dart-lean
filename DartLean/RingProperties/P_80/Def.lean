module

public import DartLean.RingProperty
public import Mathlib.Algebra.Module.Injective

@[expose] public section

universe u

namespace DartLean

@[dart_property]
def P_80 : RingProperty where
  toPred (R : Type u) [Ring R] := Module.Injective R R
  well_defined φ _ := Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv

section

universe v w

/-- `P_80` (self-injective) is invariant under `ULift`. -/
theorem P_80.ulift_iff : RingPropertyULifts.{v, w} P_80 P_80 := fun {R : Type v} [Ring R] => by
  set φ : ULift.{w} R ≃+* R := ULift.ringEquiv with hφ
  constructor
  · intro h
    have h' : Module.Injective (ULift.{w} R) (ULift.{w} R) := h
    exact Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv
  · intro h
    have h' : Module.Injective R R := h
    exact Module.Injective.of_ringEquiv φ.symm φ.symm.toSemilinearEquiv

end

end DartLean
