module

public import DartLean.RingProperty
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public section

namespace DartLean

/-- DART's `PROP_000052`, "clean": every element of `R` is the sum of a unit and an idempotent. -/
@[dart_property]
def P_52 : SymmetricRingProperty where
  toPred R := ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u
  well_defined {R S} _ _ φ h := by
    intro b
    obtain ⟨e, u, he, hu, hb⟩ := h (φ.symm b)
    refine ⟨φ e, φ u, ?_, IsUnit.map (φ : R →+* S) hu, ?_⟩
    · simpa [IsIdempotentElem] using congrArg φ he
    · simpa using congrArg φ hb 
  symmetric {R} _ h := by
    intro a
    obtain ⟨e, u, he, hu, ha⟩ := h a.unop
    refine ⟨MulOpposite.op e, MulOpposite.op u, ?_, IsUnit.op hu, ?_⟩
    · have := congrArg MulOpposite.op he
      simpa [IsIdempotentElem] using this
    · apply MulOpposite.unop_injective
      simpa using ha

section

universe v w

/-- The `P_52.well_defined` argument, restated heterogeneously. -/
theorem P_52.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u) :
    ∀ a : S, ∃ e u : S, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  intro b
  obtain ⟨e, u, he, hu, hb⟩ := h (φ.symm b)
  refine ⟨φ e, φ u, ?_, IsUnit.map (φ : R →+* S) hu, ?_⟩
  · simpa [IsIdempotentElem] using congrArg φ he
  · simpa using congrArg φ hb

/-- `P_52` (clean) is invariant under `ULift`. -/
theorem P_52.ulift_iff : RingPropertyULifts.{v, w} P_52 P_52 := fun {R : Type v} [Ring R] =>
  ⟨P_52.transfer ULift.ringEquiv, P_52.transfer ULift.ringEquiv.symm⟩

end

end DartLean
