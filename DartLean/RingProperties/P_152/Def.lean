module

public import DartLean.RingProperty
public import Mathlib.Algebra.Group.Idempotent

@[expose] public section

namespace DartLean

@[dart_property]
def P_152 : SymmetricRingProperty where
  toPred R := ∀ a : R, IsIdempotentElem a
  well_defined φ h b := by simpa [isIdempotentElem_iff] using congrArg φ <| h (φ.symm b)
  symmetric {R} _ h a := MulOpposite.unop_injective (h a.unop)

section

universe v w

/-- Heterogeneous transfer of `P_152`'s predicate (every element idempotent) along a ring
isomorphism. -/
theorem P152.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a : R, IsIdempotentElem a) : ∀ b : S, IsIdempotentElem b := fun b => by
  simpa [isIdempotentElem_iff] using congrArg φ <| h (φ.symm b)

/-- `P_152` is invariant under `ULift`. -/
theorem P_152.ulift_iff : RingPropertyULifts.{v, w} P_152 P_152 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P152.of_ringEquiv ULift.ringEquiv h, fun h => P152.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
