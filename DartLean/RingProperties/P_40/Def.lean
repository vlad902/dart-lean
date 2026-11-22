module

public import DartLean.RingProperty
public import Mathlib.Algebra.Group.Idempotent

@[expose] public section

namespace DartLean

@[dart_property]
def P_40 : SymmetricRingProperty where
  toPred R := ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e
  well_defined φ h f hf y :=
    φ.symm.injective <| by simpa using h _ (hf.map φ.symm) _
  symmetric {R} _ h e he x := by
    have heu : IsIdempotentElem e.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop he.eq
    exact MulOpposite.unop_injective (by simpa using (h e.unop heu x.unop).symm)

section

universe v w

private theorem P_40.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e) :
    ∀ f : S, IsIdempotentElem f → ∀ y : S, f * y = y * f := fun f hf y =>
  φ.symm.injective <| by simpa using h _ (hf.map φ.symm) _

/-- `P_40` is invariant under `ULift`. -/
theorem P_40.ulift_iff : RingPropertyULifts.{v, w} P_40 P_40 := fun {R : Type v} [Ring R] =>
  ⟨P_40.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_40.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
