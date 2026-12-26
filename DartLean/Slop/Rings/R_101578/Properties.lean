module

public import DartLean.Slop.Rings.R_101578.Def
public import DartLean.Slop.Rings.R_101578.UniformBridge
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.SkewMonoidField.TheoremV
public import DartLean.Slop.RingTheorems.T_253

@[expose] public section

/-! # `R_101578`: ring-property facts

Proofs of `P_m` facts about `R_101578` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### R_101578 is prime -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is prime** (`P_9`). -/
theorem P_9_R_101578 : P_9 (R_101578 prm) :=
  P_9_skewMonoidAlgebra (F := Finf prm.k) (M := Mord)

/-- **`R_101578ᵒᵖ` is prime** (`P_9` is symmetric). -/
theorem P_9_R_101578_op : P_9 (R_101578 prm)ᵐᵒᵖ :=
  (SymmetricRingProperty.symmetric_iff' _ P_9).mp (P_9_R_101578 prm)

end

section

/-! ### R_101578 is semiprime -/



open R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is semiprime** (`P_11`): it is prime. -/
theorem P_11_R_101578 : P_11 (R_101578 prm) :=
  T_29 (P_9_R_101578 prm)

/-- **`R_101578ᵒᵖ` is semiprime** (`P_11`). -/
theorem P_11_R_101578_op : P_11 (R_101578 prm)ᵐᵒᵖ :=
  T_29 (P_9_R_101578_op prm)

end

section

/-! ### R_101578 is fully prime -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is fully prime** (`P_17`): its proper ideals `0` and `U` are prime. -/
theorem P_17_R_101578 : P_17 (R_101578 prm) :=
  P_17_skewMonoidAlgebra (F := Finf prm.k) (M := Mord)

end

section

/-! ### R_101578 is Abelian -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is Abelian** (`P_40`): its only idempotents are `0` and `1`. -/
theorem P_40_R_101578 : P_40 (R_101578 prm) :=
  P_40_skewMonoidAlgebra (F := Finf prm.k) (M := Mord)

end

section

/-! ### R_101578 is not left nonsingular; its opposite is not right nonsingular

The `ColourFamilies Mord` instance is `R_101578.instColourFamilies`. -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is not left nonsingular** (`¬ P_73.left`): `l(m)` is essential for every
`m ∈ S₀`. -/
theorem not_P_73_left_R_101578 : ¬ P_73.left (R_101578 prm) :=
  SkewMonoidField.not_P_73_left (F := Finf prm.k) (M := Mord)

/-- **`R_101578ᵒᵖ` is not right nonsingular** (`¬ P_73.right`). -/
theorem not_P_73_right_R_101578_op : ¬ P_73.right (R_101578 prm)ᵐᵒᵖ := fun h =>
  not_P_73_left_R_101578 prm ((RingProperty.left_iff_right_op _).mpr h)

end

section

/-! ### R_101578 is a left V ring; its opposite is a right V ring

The proof uses only (M2), (M3), countability of `M` and faithfulness on `k(X)`. -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is a left V ring** (`P_75.left`). -/
theorem P_75_left_R_101578 : P_75.left (R_101578 prm) :=
  TheoremV.P_75_left_universalField (M := Mord) (Seed prm.k X)

/-- **`R_101578ᵒᵖ` is a right V ring** (`P_75.right`). -/
theorem P_75_right_R_101578_op : P_75.right (R_101578 prm)ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ (P_75_left_R_101578 prm)

end

section

/-! ### R_101578 has finite left uniform dimension; its opposite has finite right uniform dimension -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 has finite left uniform dimension** (`P_85.left`): it is left uniform. -/
theorem P_85_left_R_101578 : P_85.left (R_101578 prm) :=
  SkewMonoidField.P_85_left (F := Finf prm.k) (M := Mord)

/-- **`R_101578ᵒᵖ` has finite right uniform dimension** (`P_85.right`). -/
theorem P_85_right_R_101578_op : P_85.right (R_101578 prm)ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ (P_85_left_R_101578 prm)

end

section

/-! ### R_101578 is not left Goldie; its opposite is not right Goldie

A semiprime left Goldie ring is left nonsingular (`T_253_mirror`), and R_101578 is semiprime but
not left nonsingular. -/



open R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is not left Goldie** (`¬ P_86.left`): semiprime ∧ left Goldie ⟹ left nonsingular
(`T_253_mirror`), and R_101578 is semiprime (`P_11`) but not left nonsingular (`¬ P_73.left`). -/
theorem not_P_86_left_R_101578 : ¬ P_86.left (R_101578 prm) := fun h =>
  not_P_73_left_R_101578 prm (T_253_mirror.mpr ⟨h, P_11_R_101578 prm⟩).2.1

/-- **`R_101578ᵒᵖ` is not right Goldie** (`¬ P_86.right`), by `T_253`. -/
theorem not_P_86_right_R_101578_op : ¬ P_86.right (R_101578 prm)ᵐᵒᵖ := fun h =>
  not_P_73_right_R_101578_op prm (T_253.mpr ⟨h, P_11_R_101578_op prm⟩).2.1

end

section

/-! ### R_101578 is left uniform; its opposite is right uniform

The `UniformFamilies Mord` instance is `R_101578.instUniformFamilies`. -/



open SkewMonoidField R_101578 R_101578

variable (prm : R_101578.Param)

/-- **R_101578 is left uniform** (`P_105.left`). -/
theorem P_105_left_R_101578 : P_105.left (R_101578 prm) :=
  SkewMonoidField.P_105_left (F := Finf prm.k) (M := Mord)

/-- **`R_101578ᵒᵖ` is right uniform** (`P_105.right`). -/
theorem P_105_right_R_101578_op : P_105.right (R_101578 prm)ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ (P_105_left_R_101578 prm)

end

end DartLean
