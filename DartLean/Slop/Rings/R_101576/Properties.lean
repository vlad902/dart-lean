module

public import DartLean.Slop.Rings.R_101576.Def
public import DartLean.Slop.SkewMonoidField.TheoremV

@[expose] public section

/-! # `R_101576`: ring-property facts

Proofs of `P_m` facts about `R_101576` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### R_101576 is prime

The ideals are `0 ⊂ U ⊂ R`, and the action is faithful. -/



open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- **R_101576 is prime** (`P_9`). -/
theorem P_9_R_101576 : P_9 (R_101576 prm) :=
  P_9_skewMonoidAlgebra (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam)

/-- **`R_101576ᵒᵖ` is prime** (`P_9` is symmetric). -/
theorem P_9_R_101576_op : P_9 (R_101576 prm)ᵐᵒᵖ :=
  (SymmetricRingProperty.symmetric_iff' _ P_9).mp (P_9_R_101576 prm)

end

section

/-! ### R_101576 is fully prime

The ideals are `0, U, R`, and `R/U ≅ F_∞`. -/



open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- **R_101576 is fully prime** (`P_17`): its proper ideals `0` and `U` are prime. -/
theorem P_17_R_101576 : P_17 (R_101576 prm) :=
  P_17_skewMonoidAlgebra (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam)

end

section

/-! ### R_101576 is Abelian

The only idempotents are `0, 1`. -/



open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- **R_101576 is Abelian** (`P_40`): its only idempotents are `0` and `1`. -/
theorem P_40_R_101576 : P_40 (R_101576 prm) :=
  P_40_skewMonoidAlgebra (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam)

end

section

/-! ### R_101576 is not left nonsingular; its opposite is not right nonsingular

This uses the (M4) colour families (`ColourFamilies`). -/



open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- **R_101576 is not left nonsingular** (`¬ P_73.left`): `l(m)` is essential for every
`m ∈ S₀`. -/
theorem not_P_73_left_R_101576 : ¬ P_73.left (R_101576 prm) :=
  SkewMonoidField.not_P_73_left (F := Finf prm.seedParam prm.k) (M := Mfree prm.seedParam)

/-- **`R_101576ᵒᵖ` is not right nonsingular** (`¬ P_73.right`). -/
theorem not_P_73_right_R_101576_op : ¬ P_73.right (R_101576 prm)ᵐᵒᵖ := fun h =>
  not_P_73_left_R_101576 prm ((RingProperty.left_iff_right_op _).mpr h)

end

section

/-! ### R_101576 is a left V ring; its opposite is a right V ring

This is `SkewMonoidField.TheoremV.P_75_left_universalField`. -/



open SkewMonoidField R_101576

variable (prm : R_101576.Param)

/-- **R_101576 is a left V ring** (`P_75.left`). -/
theorem P_75_left_R_101576 : P_75.left (R_101576 prm) :=
  TheoremV.P_75_left_universalField (M := Mfree prm.seedParam) (Seed prm.k R_101576.X)

/-- **`R_101576ᵒᵖ` is a right V ring** (`P_75.right`). -/
theorem P_75_right_R_101576_op : P_75.right (R_101576 prm)ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ (P_75_left_R_101576 prm)

end

end DartLean
