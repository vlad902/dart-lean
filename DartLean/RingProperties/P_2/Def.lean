module

public import DartLean.RingProperty
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.SetLike

@[expose] public section

-- TODO: Should this be upstream?
-- TODO: Should IsField use Nontrivial/IsMulCommutative/IsUnit rather than its "custom" fields?
class IsDivisionRing (R : Type*) [Ring R] where
  nontrivial : Nontrivial R
  forall_isUnit : ∀ a : R, a ≠ 0 → IsUnit a

/- The addition and multiplication are definitionally equal to those of `Ring R` -/
noncomputable abbrev IsDivisionRing.toDivisionRing {R : Type*} [Ring R] (h : IsDivisionRing R) :
    DivisionRing R :=
  letI := h.nontrivial
  DivisionRing.ofIsUnitOrEqZero fun a ↦ or_iff_not_imp_right.mpr (h.forall_isUnit a)

namespace DartLean

@[dart_property]
def P_2 : SymmetricRingProperty where
  toPred R := IsDivisionRing R
  well_defined {R S} _ _ φ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨φ.toEquiv.symm.nontrivial, fun a ha ↦ MulEquiv.isUnit_map φ.symm |>.mp <| h₂ _ (by simpa)⟩
  symmetric {R} _ h := by
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨inferInstance, fun a ha ↦ ?_⟩
    exact isUnit_unop.mp <| h₂ (MulOpposite.unop a) (by simpa)

section

universe v w

private theorem P_2.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsDivisionRing R) : IsDivisionRing S := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨φ.toEquiv.symm.nontrivial, fun a ha ↦ MulEquiv.isUnit_map φ.symm |>.mp <| h₂ _ (by simpa)⟩

/-- `P_2` ("division ring") is invariant under `ULift`. -/
theorem P_2.ulift_iff : RingPropertyULifts.{v, w} P_2 P_2 := fun {R : Type v} [Ring R] =>
  ⟨P_2.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_2.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
