module

public import DartLean.Slop.RingTheorems.T_100876

@[expose] public section

universe u

namespace DartLean

/-! # `T_100972` — NI ∧ semi-Artinian (left) ∧ T-nilpotent radical (left) ⟹ semi-Artinian (right)

Own argument.  It is
`T_100876`'s proof with "symmetric" replaced by "NI" and the left T-nilpotence of `J` taken as a
hypothesis.  Let `R` be NI and left semi-Artinian with `J = J(R)` left T-nilpotent
(`P_97.left`: every sequence in `J` has some `a₀ a₁ ⋯ aₙ = 0`).

1. *`R ⧸ J` is reduced.*  Left semi-Artinian makes `J` nil and NI puts every nilpotent in `J`
   (`MaxRingSA.reducedModJ_of_P_33_of_P_177_left`).
2. *`R ⧸ J` is von Neumann regular and right semi-Artinian*: it is reduced and left
   semi-Artinian (`p177_quotient`), hence strongly regular
   (`SymmetricSA.isVonNeumannRegular_of_reduced_of_P_177_left`); a regular ring has all factor
   rings semiprime, and then left and right semi-Artinian agree
   (`PIVRing.P_177_right_of_factorSemiprime_of_P_177_left`).
3. *Lift along `J`* (`SymmetricSA.P_177_right_of_tNilpotent`): left T-nilpotence of the kernel
   lifts right semi-Artinian from `R ⧸ J` to `R`.

Neither NI nor `P_97.left` can be dropped: both weakened rules clash with DaRT's ring table.
-/

variable {R : Type u} [Ring R]

/-- **T_100972** (side codes `0:33 ∧ 2:177 ∧ 2:97 ⟹ 3:177`): *NI ∧ left semi-Artinian ∧ left
T-nilpotent Jacobson radical ⟹ right semi-Artinian.* -/
@[dart_ring_theorem]
theorem T_100972 : P_33 R ∧ P_177.left R ∧ P_97.left R → P_177.right R := by
  rintro ⟨hni, hsa, h97⟩
  have hred : MaxRingSA.ReducedModJ R := MaxRingSA.reducedModJ_of_P_33_of_P_177_left hni hsa
  have hT : IsReduced (R ⧸ Ring.jacobson R) := MaxRingSA.isReduced_quotient_jacobson_iff.mpr hred
  have hsaT : P_177.left (R ⧸ Ring.jacobson R) := p177_quotient _ hsa
  have hvnr := SymmetricSA.isVonNeumannRegular_of_reduced_of_P_177_left
    (fun a ha => hT.eq_zero a ⟨2, by rw [sq, ha]⟩) hsaT
  have hTr : P_177.right (R ⧸ Ring.jacobson R) :=
    PIVRing.P_177_right_of_factorSemiprime_of_P_177_left
      (SymmetricSA.factorSemiprime_of_isVonNeumannRegular hvnr) hsaT
  exact SymmetricSA.P_177_right_of_tNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective
    (fun g hg => h97 g fun i => (Ideal.Quotient.eq_zero_iff_mem).mp (hg i)) hTr

/-- Mirror of **T_100972** (`0:33 ∧ 3:177 ∧ 3:97 ⟹ 2:177`), by applying `T_100972` to `Rᵐᵒᵖ`. -/
theorem T_100972_mirror : P_33 R ∧ P_177.right R ∧ P_97.right R → P_177.left R :=
  fun ⟨hni, hsa, h97⟩ =>
    (RingProperty.left_iff_right_op R).mpr (T_100972 ⟨P_33.symmetric hni, hsa, h97⟩)

end DartLean
