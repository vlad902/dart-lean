module

public import DartLean.Slop.Rings.R_101576.Def

@[expose] public section

/-! # The left singular ideal of R_101576

The singular ideal is `Z(_R R) = U`, with `R/U ≅ F_∞`. -/

namespace DartLean

open SkewMonoidField R_101576

variable (p : R_101576.Param) (k : Type) [Field k]

/-- The augmentation ideal `U = ⊕_{m ≠ 1} F_∞ m` of R_101576. -/
noncomputable abbrev R_101576.U : TwoSidedIdeal (R_101576 p k) := SkewMonoidField.U (Finf p k) (Mfree p)

/-- **`Z(_R R) = U`** for R_101576. -/
theorem R_101576_singularIdeal_eq : singularIdeal (R_101576 p k) = R_101576.U p k :=
  singularIdeal_eq_U (F := Finf p k) (M := Mfree p)

/-- **`R ⧸ Z(_R R) ≃+* F_∞`**: the quotient of R_101576 by its left singular ideal is the field
`F_∞`. -/
noncomputable def R_101576.quotientSingularIdealEquiv :
    R_101576 p k ⧸ (singularIdeal (R_101576 p k)).asIdeal ≃+* Finf p k :=
  (Ideal.quotEquivOfEq (congrArg TwoSidedIdeal.asIdeal (R_101576_singularIdeal_eq p k))).trans
    (quotientUEquiv (F := Finf p k) (M := Mfree p))

end DartLean
