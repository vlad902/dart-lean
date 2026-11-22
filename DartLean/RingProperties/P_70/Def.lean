module

public import DartLean.RingProperty
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Defs

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
@[dart_property]
def P_70 : RingProperty where
  toPred R := ∀ I : Ideal R, Module.Projective R I
  well_defined φ _ J :=
    Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `P_70.well_defined` argument, restated heterogeneously. -/
theorem P_70.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, Module.Projective R I) :
    ∀ I : Ideal S, Module.Projective S I := fun J =>
  Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

/-- `P_70` (every ideal is projective) is invariant under `ULift`. -/
theorem P_70.ulift_iff : RingPropertyULifts.{v, w} P_70 P_70 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : ∀ I : Ideal (ULift.{w} R), Module.Projective (ULift.{w} R) I := h
    exact P_70.transfer ULift.ringEquiv h'
  · intro h
    have h' : ∀ I : Ideal R, Module.Projective R I := h
    exact P_70.transfer ULift.ringEquiv.symm h'

end

end DartLean
