module

public import DartLean.RingProperty
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

/-- `PROP_000098`, "simple socle": DART states it as "the right socle is a minimal
right ideal", i.e. the socle is itself a simple module.

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P_98 : RingProperty where
  toPred R := IsSimpleModule R (Ring.socle R)
  well_defined {R S} _ _ φ h := by
    rw [isSimpleModule_iff_isAtom] at h ⊢
    rw [← OrderIso.isAtom_iff φ.idealComapOrderIso, socle_comap]
    exact h

section

universe v w

theorem P_98_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_98 : RingProperty).left R) : (P_98 : RingProperty).left S := by
  change IsSimpleModule S (Ring.socle S)
  have h : IsSimpleModule R (Ring.socle R) := h
  rw [isSimpleModule_iff_isAtom] at h ⊢
  rw [← OrderIso.isAtom_iff φ.idealComapOrderIso, socle_comap]
  exact h

/-- `P_98` ("simple socle") is invariant under `ULift`. -/
theorem P_98.ulift_iff : RingPropertyULifts.{v, w} P_98 P_98 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_98_transfer ULift.ringEquiv h, fun h => P_98_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
