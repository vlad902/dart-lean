module

public import DartLean.RingProperty
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

namespace DartLean

open MulOpposite

/-- DART's "top simple" (`PROP_000029`): the quotient `R ⧸ J(R)` by the Jacobson radical is a
simple ring. -/
@[dart_property]
def P_29 : SymmetricRingProperty where
  toPred R := IsSimpleRing (R ⧸ Ring.jacobson R)
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    exact IsSimpleRing.of_ringEquiv
      (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h
  symmetric {R} _ h := by
    -- Simplicity of `R ⧸ J(R)` passes to its opposite ring by the Mathlib instance.
    have hop : IsSimpleRing (R ⧸ Ring.jacobson R)ᵐᵒᵖ := inferInstance
    have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) := by
      intro y
      obtain ⟨q, rfl⟩ : ∃ q, op q = y := ⟨unop y, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨op r, rfl⟩
    -- `Rᵐᵒᵖ ⧸ ker(Rᵐᵒᵖ → (R ⧸ J(R))ᵐᵒᵖ) ≃+* (R ⧸ J(R))ᵐᵒᵖ`, and that kernel is `J(Rᵐᵒᵖ)`.
    have hq : IsSimpleRing
        (Rᵐᵒᵖ ⧸ RingHom.ker (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)))) :=
      IsSimpleRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm hop
    exact IsSimpleRing.of_ringEquiv (Ideal.quotEquivOfEq (ker_op_quotient_mk R)) hq

section

universe v w

private theorem P_29.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSimpleRing (R ⧸ Ring.jacobson R)) : IsSimpleRing (S ⧸ Ring.jacobson S) := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  exact IsSimpleRing.of_ringEquiv
    (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h

/-- `P_29` is invariant under `ULift`. -/
theorem P_29.ulift_iff : RingPropertyULifts.{v, w} P_29 P_29 := fun {R : Type v} [Ring R] =>
  ⟨P_29.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_29.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
