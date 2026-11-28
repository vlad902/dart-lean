module

public import DartLean.Slop.RingTheorems.T_101477.FiniteDetectors
public import DartLean.Slop.Duo.LamDugasQuasiDuo

@[expose] public section

namespace DartLean

/-! # Left quasi-duo rings with left annihilator ACC and right principal injectivity are semiprimary

The ACC and principal injectivity give finitely many primitive factors detecting the
Jacobson radical and make the radical nilpotent. The factors are division rings
because left quasi-duo descends to quotients and a left primitive left quasi-duo ring
is a division ring (Lam and Dugas, Proposition 4.1).

No published source for the full rule is known.
-/

variable {R : Type u} [Ring R]

/-- Left quasi-duo and the two mixed-side annihilator hypotheses imply semiprimary. -/
@[dart_ring_theorem]
theorem T_101478 : P_96.left R ∧ P_89.left R ∧ P_95.right R → P_20 R := by
  rintro ⟨hqd, hacc, hinj⟩
  refine FiniteSocleDetectors.isSemiprimaryRing_of_artinian_factors hacc hinj fun s hs => ?_
  have : IsSimpleModule R (Ideal.span ({s} : Set R)) := isSimpleModule_iff_isAtom.mpr hs
  have hdiv := LDQD.P_2_of_P_74_left_of_P_96_left
    (FiniteSocleDetectors.quotient_annihilator_primitive (M := Ideal.span ({s} : Set R)))
    (YuQD.P_96_left_of_surjective _ Ideal.Quotient.mk_surjective hqd)
  let _ := IsDivisionRing.toDivisionRing hdiv
  infer_instance

/-- Right-sided mirror of `T_101478`. -/
theorem T_101478_right : P_96.right R ∧ P_89.right R ∧ P_95.left R → P_20 R :=
  fun ⟨hqd, hacc, hinj⟩ => (P_20.symmetric_iff R).mpr
    (T_101478 (R := Rᵐᵒᵖ) ⟨hqd, hacc, RingProperty.right_op_of_left R hinj⟩)

end DartLean
