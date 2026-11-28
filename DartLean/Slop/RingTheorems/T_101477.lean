module

public import DartLean.Slop.RingTheorems.T_101477.FiniteDetectors
public import DartLean.Slop.RingTheorems.T_100015
public import DartLean.Slop.PI.PISurjective

@[expose] public section

namespace DartLean

/-! # PI rings with left annihilator ACC and right principal injectivity are semiprimary

Right principal injectivity and the ACC on left annihilators give a finite family of
minimal left ideals whose module annihilators intersect in the Jacobson radical.
Kaplansky's theorem makes their primitive quotients Artinian. Only those primitive
quotients need to satisfy a polynomial identity. The ACC and principal injectivity
give the nilpotence of the radical by `T_101384`.

No published source for the full rule is known. Kaplansky's theorem
and the principal-injectivity results of Nicholson and Yousif supply the ingredients.
-/

variable {R : Type u} [Ring R]

/-- Under the two annihilator hypotheses, it suffices that the primitive factors
corresponding to minimal left ideals are PI. -/
theorem FiniteSocleDetectors.isSemiprimaryRing_of_pi_factors (hacc : P_89.left R)
    (hinj : P_95.right R)
    (hpi : ∀ s : R, IsAtom (Ideal.span ({s} : Set R)) →
      P_51 (R ⧸ Module.annihilator R (Ideal.span ({s} : Set R)))) :
    IsSemiprimaryRing R := by
  refine isSemiprimaryRing_of_artinian_factors hacc hinj fun s hs => ?_
  have : IsSimpleModule R (Ideal.span ({s} : Set R)) := isSimpleModule_iff_isAtom.mpr hs
  exact (Kaplansky.P_4_of_P_74_of_P_51 (quotient_annihilator_primitive
    (M := Ideal.span ({s} : Set R))) (hpi s hs)).2

/-- PI and the two mixed-side annihilator hypotheses imply that the ring is semiprimary. -/
@[dart_ring_theorem]
theorem T_101477 : P_51 R ∧ P_89.left R ∧ P_95.right R → P_20 R :=
  fun ⟨hpi, hacc, hinj⟩ => FiniteSocleDetectors.isSemiprimaryRing_of_pi_factors hacc hinj
    fun _ _ => P51.P_51_of_surjective _ Ideal.Quotient.mk_surjective hpi

/-- Right-sided mirror of `T_101477`. -/
theorem T_101477_right : P_51 R ∧ P_89.right R ∧ P_95.left R → P_20 R :=
  fun ⟨hpi, hacc, hinj⟩ => (P_20.symmetric_iff R).mpr
    (T_101477 (R := Rᵐᵒᵖ) ⟨P_51.symmetric hpi, hacc, RingProperty.right_op_of_left R hinj⟩)

end DartLean
