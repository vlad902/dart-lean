module

public import DartLean.RingProperty
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

namespace DartLean

open MulOpposite

@[dart_property]
def P_24 : SymmetricRingProperty where
  toPred R := IsArtinianRing (R ⧸ Ring.jacobson R)
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    exact (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm).isArtinianRing
  symmetric {R} _ h := by
    -- `R ⧸ J(R)` is semiprimitive, so being Artinian makes it semisimple.
    have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) := by
      intro y
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (unop y)
      exact ⟨op r, by simp [hr]⟩
    have hq : IsArtinianRing
        (Rᵐᵒᵖ ⧸ RingHom.ker (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)))) :=
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.isArtinianRing
    exact (Ideal.quotEquivOfEq (ker_op_quotient_mk R)).isArtinianRing

section

universe v w

private theorem P_24.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsArtinianRing (R ⧸ Ring.jacobson R)) : IsArtinianRing (S ⧸ Ring.jacobson S) := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  exact (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm).isArtinianRing

/-- `P_24` is invariant under `ULift`. -/
theorem P_24.ulift_iff : RingPropertyULifts.{v, w} P_24 P_24 := fun {R : Type v} [Ring R] =>
  ⟨P_24.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_24.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
