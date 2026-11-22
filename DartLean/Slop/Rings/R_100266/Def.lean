module

public import DartLean.Slop.Rings.R_109.Properties
public import DartLean.Slop.RingTheorems.T_382
public import DartLean.Slop.RingProperties.P_63.Meta
public import DartLean.Slop.RingProperties.P_64.Meta
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # R_100266 = `M₂(R_109)`: Noetherian, hereditary, V-ring, not PCI

`M₂(D)` for Cozzens' PCI domain `D = R_109` is Noetherian, hereditary and a V-ring on both sides
(all Morita invariant), but it is neither a domain nor semisimple, so it is not right PCI
(Faith/Damiano: a PCI ring is semisimple or a domain).

This refutes C. Faith, *Algebra: Rings, Modules and Categories I*, Grundlehren 190 (1973),
Exercises for Chapter 7, Exercise 3A (p. 363): "for `R` left Noetherian and left hereditary, right Noetherian ∧
right PCI ⟺ right hereditary ∧ right V-ring". Boyle's own statement (A. K. Boyle, *Hereditary
QI-rings*, Trans. AMS 192 (1974), Cor. 10) carries the extra hypothesis "right Ore **domain**";
that corrected form is `T_100198`. -/

namespace R_100266

open MulOpposite

private theorem right_of_mopMatrix (P : RingProperty.{u}) {S : Type u} [Ring S]
    (h : P.left (Matrix (Fin 2) (Fin 2) Sᵐᵒᵖ)) : P.right (Matrix (Fin 2) (Fin 2) S) :=
  P.well_defined RingEquiv.mopMatrix h

/-- `M₂(R_109)` is not right PCI. -/
theorem not_P_147_right_matrix_R_109 : ¬ P_147.right (Matrix (Fin 2) (Fin 2) R_109.{u}) := by
  intro h
  have h' : IsLeftPCIRing (Matrix (Fin 2) (Fin 2) R_109.{u}ᵐᵒᵖ) :=
    P_147.well_defined RingEquiv.mopMatrix.symm h
  rcases Damiano.thm1 h' with hss | ⟨hdom, -⟩
  · have hart : P_63.left (Matrix (Fin 2) (Fin 2) R_109.{u}ᵐᵒᵖ) :=
      (inferInstance : IsArtinianRing _)
    exact not_P_63_right_R_109
      (MP_1_P_63 (IsMoritaEquivalent.symm ℤ (IsMoritaEquivalent.matrix _ ℤ)) hart)
  · have h0 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R_109.{u}ᵐᵒᵖ) :
        Matrix (Fin 2) (Fin 2) R_109.{u}ᵐᵒᵖ) * Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact one_ne_zero (α := R_109.{u}ᵐᵒᵖ) (by simpa using congrFun (congrFun h0 0) 0)
    · exact one_ne_zero (α := R_109.{u}ᵐᵒᵖ) (by simpa using congrFun (congrFun h0 1) 1)

/-- Faith, *Algebra I*, Ch. 7 Exercise 3A is false: there is a left Noetherian, left hereditary ring
(`M₂(R_109)`) that is right hereditary and a right V-ring but not right PCI. -/
theorem not_faith_algebraI_ex_7_3A : ¬ ∀ (R : Type u) [Ring R], P_64.left R ∧ P_70.left R →
    (P_64.right R ∧ P_147.right R ↔ P_70.right R ∧ P_75.right R) := by
  intro H
  have hL := T_382 (R := R_109.{u}) P_147_left_R_109
  have hR := T_382 (R := R_109.{u}ᵐᵒᵖ) P_147_right_R_109
  have key := H (Matrix (Fin 2) (Fin 2) R_109.{u})
    ⟨MP_2_P_64 2 (by norm_num) hL.1, MP_2_P_70 2 (by norm_num) hL.2.2⟩
  exact not_P_147_right_matrix_R_109 (key.2
    ⟨right_of_mopMatrix _ (MP_2_P_70 2 (by norm_num) hR.2.2),
      right_of_mopMatrix _ (MP_2_P_75 2 (by norm_num) hR.2.1)⟩).2

end R_100266

end DartLean
