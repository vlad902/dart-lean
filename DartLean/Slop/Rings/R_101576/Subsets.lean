module

public import DartLean.Slop.Rings.R_101576.Def

@[expose] public section

/-! # The left singular ideal of R_101576

The singular ideal is `Z(_R R) = U`, with `R/U ≅ F_∞`. -/

namespace DartLean

open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- The augmentation ideal `U = ⊕_{m ≠ 1} F_∞ m` of R_101576. -/
noncomputable abbrev R_101576.U : TwoSidedIdeal (R_101576 prm) := SkewMonoidField.U (Finf prm.seedParam prm.k) (Mfree prm.seedParam)

/-- **`Z(_R R) = U`** for R_101576. -/
theorem R_101576_singularIdeal_eq : singularIdeal (R_101576 prm) = R_101576.U prm :=
  singularIdeal_eq_U (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam)

/-- **`R ⧸ Z(_R R) ≃+* F_∞`**: the quotient of R_101576 by its left singular ideal is the field
`F_∞`. -/
noncomputable def R_101576.quotientSingularIdealEquiv :
    R_101576 prm ⧸ (singularIdeal (R_101576 prm)).asIdeal ≃+* Finf prm.seedParam prm.k :=
  (Ideal.quotEquivOfEq (congrArg TwoSidedIdeal.asIdeal (R_101576_singularIdeal_eq prm))).trans
    (quotientUEquiv (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam))

end DartLean
