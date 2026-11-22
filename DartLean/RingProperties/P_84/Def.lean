module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

@[dart_property]
def P_84 : RingProperty where
  toPred R := ∀ I : Ideal R, I.IsTwoSided
  well_defined {R S} _ _ φ h J := by
    -- TODO Mathlib.RingTheory.Ideal.Maps `Ideal.instIsTwoSidedComap` requires RingHomClass.toRingHom
    -- in the instance type so we can't just use φ.toRingHom or φ below. Should this be corrected?
    -- Ideal.instIsTwoSidedMapRingHomOfRingHomSurjective is on a plain ring hom (from RingHomSurjective)
    rw [← Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J]
    infer_instance

section

universe v w

/-- The `P_84.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P_84.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.IsTwoSided) : ∀ I : Ideal S, I.IsTwoSided := fun J => by
  rw [← Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J]
  infer_instance

/-- `P_84` (every ideal is two-sided) is invariant under `ULift`. -/
theorem P_84.ulift_iff : RingPropertyULifts.{v, w} P_84 P_84 := fun {R : Type v} [Ring R] =>
  ⟨P_84.transfer ULift.ringEquiv, P_84.transfer ULift.ringEquiv.symm⟩

end

end DartLean
