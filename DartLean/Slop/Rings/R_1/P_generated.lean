module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingTheorems.T_301
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_100145
public import DartLean.Slop.RingTheorems.T_100323
public import DartLean.Slop.RingTheorems.T_100690
public import DartLean.Slop.RingTheorems.T_100787
public import DartLean.Slop.RingTheorems.T_101054
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_204
public import DartLean.Slop.RingTheorems.T_246
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.Slop.RingTheorems.T_293
public import DartLean.Slop.RingTheorems.T_30
public import DartLean.Slop.RingTheorems.T_325
public import DartLean.Slop.RingTheorems.T_405
public import DartLean.Slop.RingTheorems.T_413
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.RingTheorems.T_600
public import DartLean.Slop.RingTheorems.T_601
public import DartLean.Slop.RingTheorems.T_63
public import DartLean.Slop.RingTheorems.T_64
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.Rings.R_1.P_101
public import DartLean.Slop.Rings.R_1.P_124
public import DartLean.Slop.Rings.R_1.P_31
public import DartLean.Slop.Rings.R_1.P_65

@[expose] public section

/-! # Derived facts for `R_1` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_293). -/
theorem P_8_R_1 : P_8 R_1 := by
  have h0 : P_124 R_1 := P_124_R_1
  have t0 := T_293 (R := R_1)
  tauto

/-- Derived (LOG_601). -/
theorem P_64_left_R_1 : P_64.left R_1 := by
  have h0 : P_65.left R_1 := P_65_left_R_1
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_1) (P_1_R_1)
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_1) (P_1_R_1)
  have t0 := T_601 (R := R_1)
  tauto

/-- Derived (LOG_601). -/
theorem P_64_right_R_1 : P_64.right R_1 := by
  have h0 : P_65.right R_1 := P_65_right_R_1
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_1) (P_1_R_1)
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_1) (P_1_R_1)
  have t0 := T_601 (R := R_1)
  tauto

/-- Derived (LOG_10). -/
theorem P_86_right_R_1 : P_86.right R_1 := by
  have h0 : P_64.right R_1 := P_64_right_R_1
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_1) (P_1_R_1)
  have c86 := RingProperty.left_iff_right_of_isMulCommutative (P := P_86) (R := R_1) (P_1_R_1)
  have t0 := T_10 (R := R_1)
  tauto

/-- Derived (LOG_116). -/
theorem P_85_right_R_1 : P_85.right R_1 := by
  have h0 : P_86.right R_1 := P_86_right_R_1
  have c85 := RingProperty.left_iff_right_of_isMulCommutative (P := P_85) (R := R_1) (P_1_R_1)
  have c86 := RingProperty.left_iff_right_of_isMulCommutative (P := P_86) (R := R_1) (P_1_R_1)
  have t0 := T_116 (R := R_1)
  grind

/-- Derived (std). -/
theorem P_85_either_R_1 : (P_85.left R_1 ∨ P_85.right R_1) := by
  have h0 : P_85.right R_1 := P_85_right_R_1
  tauto

/-- Derived (LOG_462). -/
theorem P_72_right_R_1 : P_72.right R_1 := by
  have h0 : P_8 R_1 := P_8_R_1
  have c72 := RingProperty.left_iff_right_of_isMulCommutative (P := P_72) (R := R_1) (P_1_R_1)
  have t0 := T_462 (R := R_1)
  tauto

/-- Derived (LOG_600). -/
theorem P_68_right_R_1 : P_68.right R_1 := by
  have h0 : P_65.right R_1 := P_65_right_R_1
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_1) (P_1_R_1)
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_1) (P_1_R_1)
  have t0 := T_600 (R := R_1)
  tauto

/-- Derived (LOG_52). -/
theorem P_67_right_R_1 : P_67.right R_1 := by
  have h0 : P_68.right R_1 := P_68_right_R_1
  have c67 := RingProperty.left_iff_right_of_isMulCommutative (P := P_67) (R := R_1) (P_1_R_1)
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_1) (P_1_R_1)
  have t0 := T_52 (R := R_1)
  tauto

/-- Derived (LOG_591). -/
theorem P_71_right_R_1 : P_71.right R_1 := by
  have h0 : P_72.right R_1 := P_72_right_R_1
  have h1 : P_67.right R_1 := P_67_right_R_1
  have c67 := RingProperty.left_iff_right_of_isMulCommutative (P := P_67) (R := R_1) (P_1_R_1)
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_1) (P_1_R_1)
  have c72 := RingProperty.left_iff_right_of_isMulCommutative (P := P_72) (R := R_1) (P_1_R_1)
  have t0 := T_591 (R := R_1)
  tauto

/-- Derived (LOG_263). -/
theorem P_71_left_R_1 : P_71.left R_1 := by
  have h0 : (P_85.left R_1 ∨ P_85.right R_1) := P_85_either_R_1
  have h1 : P_71.right R_1 := P_71_right_R_1
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_1) (P_1_R_1)
  have c85 := RingProperty.left_iff_right_of_isMulCommutative (P := P_85) (R := R_1) (P_1_R_1)
  have t0 := T_263 (R := R_1)
  tauto

/-- Derived (LOG_204). -/
theorem P_70_left_R_1 : P_70.left R_1 := by
  have h0 : P_64.left R_1 := P_64_left_R_1
  have h1 : P_71.left R_1 := P_71_left_R_1
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_1) (P_1_R_1)
  have c70 := RingProperty.left_iff_right_of_isMulCommutative (P := P_70) (R := R_1) (P_1_R_1)
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_1) (P_1_R_1)
  have t0 := T_204 (R := R_1)
  tauto

/-- Derived (LOG_204). -/
theorem P_70_right_R_1 : P_70.right R_1 := by
  have h0 : P_64.right R_1 := P_64_right_R_1
  have h1 : P_71.right R_1 := P_71_right_R_1
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_1) (P_1_R_1)
  have c70 := RingProperty.left_iff_right_of_isMulCommutative (P := P_70) (R := R_1) (P_1_R_1)
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_1) (P_1_R_1)
  have t0 := T_204 (R := R_1)
  tauto

/-- Derived (std). -/
theorem P_70_both_R_1 : (P_70.left R_1 ∧ P_70.right R_1) := by
  have h0 : P_70.left R_1 := P_70_left_R_1
  have h1 : P_70.right R_1 := P_70_right_R_1
  tauto

/-- Derived (LOG_267). -/
theorem P_111_R_1 : P_111 R_1 := by
  have h0 : P_1 R_1 := P_1_R_1
  have h1 : P_8 R_1 := P_8_R_1
  have h2 : (P_70.left R_1 ∧ P_70.right R_1) := P_70_both_R_1
  have c70 := RingProperty.left_iff_right_of_isMulCommutative (P := P_70) (R := R_1) (P_1_R_1)
  have t0 := T_267 (R := R_1)
  tauto

/-- Derived (LOG_63). -/
theorem P_37_R_1 : P_37 R_1 := by
  have h0 : P_8 R_1 := P_8_R_1
  have t0 := T_63 (R := R_1)
  grind

/-- Derived (LOG_132). -/
theorem not_P_50_R_1_gen : ¬ P_50 R_1 := by
  have h0 : ¬ P_31 R_1 := not_P_31_R_1
  have t0 := T_132 (R := R_1)
  tauto

/-- Derived (LOG_102). -/
theorem not_P_25_R_1 : ¬ P_25 R_1 := by
  have h0 : ¬ P_50 R_1 := not_P_50_R_1_gen
  have t0 := T_102 (R := R_1)
  tauto

/-- Derived (LOG_96). -/
theorem not_P_23_R_1 : ¬ P_23 R_1 := by
  have h0 : ¬ P_25 R_1 := not_P_25_R_1
  have t0 := T_96 (R := R_1)
  tauto

end DartLean
