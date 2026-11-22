module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

@[dart_property]
def P_104 : RingProperty where
  toPred R := ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)
  well_defined φ h I J K := φ.idealComapOrderIso.injective (by simp [h])

section

universe v w

theorem P_104_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_104 : RingProperty).left R) : (P_104 : RingProperty).left S := by
  change ∀ I J K : Ideal S, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K
  have h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := h
  exact fun I J K => φ.idealComapOrderIso.injective (by simp [h])

/-- `P_104` (ideal-lattice distributivity) is invariant under `ULift`. -/
theorem P_104.ulift_iff : RingPropertyULifts.{v, w} P_104 P_104 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_104_transfer ULift.ringEquiv h, fun h => P_104_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
