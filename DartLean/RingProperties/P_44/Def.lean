module

public import DartLean.RingProperty
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

namespace DartLean

@[dart_property]
def P_44 : SymmetricRingProperty where
  toPred R := InvariantBasisNumber R
  -- TODO: We should have this upstream.
  well_defined {R S} _ _ φ h := by
    refine ⟨fun {n m} a => ?_⟩
    -- View `S` (hence `Fin n → S`) as an `R`-module by pulling its own `S`-module structure back
    -- along `φ : R →+* S`; conjugating `a` with the resulting φ-twisted pointwise equivalences
    -- `Fin n → R ≃ₗ[R] Fin n → S` turns `a` into an `R`-linear equivalence, to which `h` applies.
    let : Module R S := Module.compHom S φ.toRingHom
    let en : (Fin n → R) ≃ₗ[R] Fin n → S :=
      LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
    let em : (Fin m → R) ≃ₗ[R] Fin m → S :=
      LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
    let aR : (Fin n → S) ≃ₗ[R] Fin m → S := { a with map_smul' := fun r x => a.map_smul (φ r) x }
    exact (invariantBasisNumber_iff R).mp h (en.trans (aR.trans em.symm))
  symmetric {R} _ h := MulOpposite.invariantBasisNumber_iff.mpr h

section

universe v w

theorem P_44.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : InvariantBasisNumber R) : InvariantBasisNumber S := by
  refine ⟨fun {n m} a => ?_⟩
  let : Module R S := Module.compHom S φ.toRingHom
  let en : (Fin n → R) ≃ₗ[R] Fin n → S :=
    LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
  let em : (Fin m → R) ≃ₗ[R] Fin m → S :=
    LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
  let aR : (Fin n → S) ≃ₗ[R] Fin m → S := { a with map_smul' := fun r x => a.map_smul (φ r) x }
  exact (invariantBasisNumber_iff R).mp h (en.trans (aR.trans em.symm))

/-- `P_44` ("invariant basis number") is invariant under `ULift`. -/
theorem P_44.ulift_iff : RingPropertyULifts.{v, w} P_44 P_44 := fun {R : Type v} [Ring R] =>
  ⟨P_44.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_44.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
