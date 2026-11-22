module

public import DartLean.RingProperty
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

namespace DartLean

/-- `PROP_000099`, "finitely generated socle": DART states it as "finitely generated
right socle".

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P_99 : RingProperty where
  toPred R := (Ring.socle R).FG
  well_defined {R S} _ _ φ h := socle_map φ ▸ h.map (φ : R →+* S)

section

universe v w

theorem P_99_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_99 : RingProperty).left R) : (P_99 : RingProperty).left S := by
  change (Ring.socle S).FG
  have h : (Ring.socle R).FG := h
  exact socle_map φ ▸ h.map (φ : R →+* S)

/-- `P_99` ("finitely generated socle") is invariant under `ULift`. -/
theorem P_99.ulift_iff : RingPropertyULifts.{v, w} P_99 P_99 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_99_transfer ULift.ringEquiv h, fun h => P_99_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
