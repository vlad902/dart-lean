module

public import DartLean.Slop.Rings.R_101578.Def
public import DartLean.Slop.Rings.R_101578.UniformBridge
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

/-! # The singular ideals of R_101578 and of its opposite

For the opposite ring `T = R_101578ᵒᵖ`, the right singular ideal `Z(T_T)` is
`(singularIdeal Tᵐᵒᵖ).unop` (the left singular ideal of `Tᵐᵒᵖ`, pulled back to `T`); it is
`U.op ≠ 0` and `T / Z(T_T) ≅ F_∞` is a field — the "R/Z a division ring" subcase of the uniform case
of the semiprime-right-V-ring Goldie question. -/

namespace DartLean

open SkewMonoidField R_101578 R_101578 MulOpposite

variable (prm : R_101578.Param)

/-- The augmentation ideal `U = ⊕_{m ≠ 1} F_∞ m` of R_101578. -/
noncomputable abbrev R_101578.U : TwoSidedIdeal (R_101578 prm) := SkewMonoidField.U (Finf prm.k) Mord

/-- `U ≠ 0`. -/
theorem R_101578.U_ne_bot : R_101578.U prm ≠ ⊥ :=
  SkewMonoidField.U_ne_bot (F := Finf prm.k) (M := Mord)

/-- **`Z(_R R) = U`** for R_101578. -/
theorem R_101578_singularIdeal_eq : singularIdeal (R_101578 prm) = R_101578.U prm :=
  singularIdeal_eq_U (F := Finf prm.k) (M := Mord)

/-- **`R ⧸ Z(_R R) ≃+* F_∞`**: the quotient of R_101578 by its left singular ideal is the field
`F_∞`. -/
noncomputable def R_101578.quotientSingularIdealEquiv :
    R_101578 prm ⧸ (singularIdeal (R_101578 prm)).asIdeal ≃+* Finf prm.k :=
  (Ideal.quotEquivOfEq (congrArg TwoSidedIdeal.asIdeal (R_101578_singularIdeal_eq prm))).trans
    (quotientUEquiv (F := Finf prm.k) (M := Mord))

/-- **`Z((Rᵒᵖ)_{Rᵒᵖ}) = Uᵒᵖ`**: the right singular ideal of `R_101578ᵒᵖ`. -/
theorem R_101578_op_rightSingularIdeal_eq :
    (singularIdeal (R_101578 prm)ᵐᵒᵖᵐᵒᵖ).unop = (R_101578.U prm).op := by
  ext z
  rw [TwoSidedIdeal.mem_unop_iff, TwoSidedIdeal.mem_op_iff,
    mem_singularIdeal_congr (RingEquiv.opOp (R_101578 prm)), ← R_101578_singularIdeal_eq]
  rfl

/-- The right singular ideal of `R_101578ᵒᵖ` is nonzero. -/
theorem R_101578_op_rightSingularIdeal_ne_bot :
    (singularIdeal (R_101578 prm)ᵐᵒᵖᵐᵒᵖ).unop ≠ ⊥ := by
  rw [R_101578_op_rightSingularIdeal_eq]
  intro h
  apply R_101578.U_ne_bot prm
  ext x
  constructor
  · intro hx
    have : op x ∈ (R_101578.U prm).op := TwoSidedIdeal.mem_op_iff.mpr hx
    rw [h] at this
    simpa using this
  · intro hx
    rw [TwoSidedIdeal.mem_bot] at hx
    rw [hx]
    exact (R_101578.U prm).zero_mem

/-- The augmentation of `R_101578ᵒᵖ` onto the (commutative) field `F_∞`. -/
noncomputable def R_101578.augOp : (R_101578 prm)ᵐᵒᵖ →+* Finf prm.k :=
  (RingEquiv.toOpposite (Finf prm.k)).symm.toRingHom.comp (aug (Finf prm.k) Mord).op

theorem R_101578.augOp_surjective : Function.Surjective (R_101578.augOp prm) := fun f => by
  obtain ⟨x, hx⟩ := aug_surjective (F := Finf prm.k) (M := Mord) f
  exact ⟨op x, by simp [R_101578.augOp, hx]⟩

theorem R_101578.op_rightSingularIdeal_asIdeal_eq_ker :
    ((singularIdeal (R_101578 prm)ᵐᵒᵖᵐᵒᵖ).unop).asIdeal = RingHom.ker (R_101578.augOp prm) := by
  ext z
  rw [TwoSidedIdeal.mem_asIdeal, R_101578_op_rightSingularIdeal_eq, TwoSidedIdeal.mem_op_iff,
    RingHom.mem_ker, mem_U]
  simp [R_101578.augOp, aug_apply]

/-- **`Rᵒᵖ ⧸ Z((Rᵒᵖ)_{Rᵒᵖ}) ≃+* F_∞`**: the quotient of `R_101578ᵒᵖ` by its right singular ideal is
the field `F_∞` (in particular a division ring). -/
noncomputable def R_101578.opQuotientRightSingularIdealEquiv :
    (R_101578 prm)ᵐᵒᵖ ⧸ ((singularIdeal (R_101578 prm)ᵐᵒᵖᵐᵒᵖ).unop).asIdeal ≃+* Finf prm.k :=
  (Ideal.quotEquivOfEq (R_101578.op_rightSingularIdeal_asIdeal_eq_ker prm)).trans
    (RingHom.quotientKerEquivOfSurjective (R_101578.augOp_surjective prm))

end DartLean
