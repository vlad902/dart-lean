module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

@[dart_property]
def P_10 : SymmetricRingProperty where
  toPred R := IsReduced R
  well_defined φ _ := isReduced_of_injective φ.symm.toMonoidWithZeroHom φ.symm.injective
  symmetric _ := inferInstance

section

universe v w

private theorem P_10.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsReduced R) : IsReduced S :=
  isReduced_of_injective φ.symm.toMonoidWithZeroHom φ.symm.injective

/-- `P_10` ("reduced") is invariant under `ULift`. -/
theorem P_10.ulift_iff : RingPropertyULifts.{v, w} P_10 P_10 := fun {R : Type v} [Ring R] =>
  ⟨P_10.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_10.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
