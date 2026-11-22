module

public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_162.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_36.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingTheorems.T_65
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.RingTheorems.T_100026
public import DartLean.Slop.RingTheorems.T_100094
public import DartLean.Slop.RingTheorems.T_100214
public import DartLean.Slop.RingTheorems.T_100216
public import DartLean.Slop.RingTheorems.T_100218
public import DartLean.Slop.RingTheorems.T_100245
public import DartLean.Slop.RingTheorems.T_100787
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.Slop.RingTheorems.T_142
public import DartLean.Slop.RingTheorems.T_147
public import DartLean.Slop.RingTheorems.T_165
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_44
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.RingTheorems.T_471
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.RingTheorems.T_57
public import DartLean.Slop.RingTheorems.T_578
public import DartLean.Slop.RingTheorems.T_64
public import DartLean.Slop.RingTheorems.T_66
public import DartLean.Slop.Rings.R_165.Def

@[expose] public section

/-! # Derived facts for `R_165` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_93_either_R_165 : (P_93.left R_165 ∨ P_93.right R_165) := by
  have h0 : P_93.right R_165 := P_93_right_R_165
  tauto

/-- Derived (LOG_139). -/
theorem P_15_R_165 : P_15 R_165 := by
  have h0 : (P_93.left R_165 ∨ P_93.right R_165) := P_93_either_R_165
  have t0 := T_139 (R := R_165)
  tauto

/-- Derived (LOG_142). -/
theorem P_8_R_165 : P_8 R_165 := by
  have h0 : P_15 R_165 := P_15_R_165
  have t0 := T_142 (R := R_165)
  tauto

/-- Derived (LOG_65). -/
theorem P_10_R_165 : P_10 R_165 := by
  have h0 : P_8 R_165 := P_8_R_165
  have t0 := T_65 (R := R_165)
  tauto

/-- Derived (LOG_100787). -/
theorem P_35_R_165 : P_35 R_165 := by
  have h0 : P_10 R_165 := P_10_R_165
  have t0 := T_100787 (R := R_165)
  tauto

/-- Derived (LOG_179). -/
theorem P_32_R_165 : P_32 R_165 := by
  have h0 : P_35 R_165 := P_35_R_165
  have t0 := T_179 (R := R_165)
  tauto

/-- Derived (LOG_64). -/
theorem P_34_R_165 : P_34 R_165 := by
  have h0 : P_8 R_165 := P_8_R_165
  have t0 := T_64 (R := R_165)
  tauto

/-- Derived (LOG_147). -/
theorem P_33_R_165 : P_33 R_165 := by
  have h0 : P_34 R_165 := P_34_R_165
  have t0 := T_147 (R := R_165)
  tauto

/-- Derived (LOG_44). -/
theorem P_36_R_165 : P_36 R_165 := by
  have h0 : P_10 R_165 := P_10_R_165
  have t0 := T_44 (R := R_165)
  tauto

/-- Derived (LOG_462). -/
theorem P_72_left_R_165 : P_72.left R_165 := by
  have h0 : P_8 R_165 := P_8_R_165
  have t0 := T_462 (R := R_165)
  tauto

/-- Derived (LOG_462). -/
theorem P_72_right_R_165 : P_72.right R_165 := by
  have h0 : P_8 R_165 := P_8_R_165
  have t0m := T_462 (R := R_165ᵐᵒᵖ)
  have s8 := SymmetricRingProperty.symmetric_iff' R_165 P_8
  have o72 := RingProperty.left_iff_right_op (P := P_72) R_165
  tauto

/-- Derived (LOG_100218). -/
theorem P_40_R_165 : P_40 R_165 := by
  have h0 : P_10 R_165 := P_10_R_165
  have h1 : P_72.left R_165 := P_72_left_R_165
  have h2 : P_72.right R_165 := P_72_right_R_165
  have t0 := T_100218 (R := R_165)
  tauto

/-- Derived (LOG_100026). -/
theorem P_88_right_R_165 : P_88.right R_165 := by
  have h0 : P_93.right R_165 := P_93_right_R_165
  have t0m := T_100026 (R := R_165ᵐᵒᵖ)
  have o88 := RingProperty.left_iff_right_op (P := P_88) R_165
  have o93 := RingProperty.left_iff_right_op (P := P_93) R_165
  tauto

/-- Derived (std). -/
theorem P_88_either_R_165 : (P_88.left R_165 ∨ P_88.right R_165) := by
  have h0 : P_88.right R_165 := P_88_right_R_165
  tauto

/-- Derived (LOG_117). -/
theorem P_39_R_165 : P_39 R_165 := by
  have h0 : (P_88.left R_165 ∨ P_88.right R_165) := P_88_either_R_165
  have t0 := T_117 (R := R_165)
  grind

/-- Derived (LOG_151). -/
theorem P_41_R_165 : P_41 R_165 := by
  have h0 : P_39 R_165 := P_39_R_165
  have t0 := T_151 (R := R_165)
  tauto

/-- Derived (LOG_578). -/
theorem P_157_both_R_165 : (P_157.left R_165 ∧ P_157.right R_165) := by
  have h0 : P_8 R_165 := P_8_R_165
  have t0 := T_578 (R := R_165)
  tauto

/-- Derived (std). -/
theorem P_157_right_R_165 : P_157.right R_165 := by
  have h0 : (P_157.left R_165 ∧ P_157.right R_165) := P_157_both_R_165
  tauto

/-- Derived (LOG_471). -/
theorem P_158_R_165 : P_158 R_165 := by
  have h0 : P_157.right R_165 := P_157_right_R_165
  have t0m := T_471 (R := R_165ᵐᵒᵖ)
  have o157 := RingProperty.left_iff_right_op (P := P_157) R_165
  have s158 := SymmetricRingProperty.symmetric_iff' R_165 P_158
  tauto

/-- Derived (std). -/
theorem P_157_left_R_165 : P_157.left R_165 := by
  have h0 : (P_157.left R_165 ∧ P_157.right R_165) := P_157_both_R_165
  tauto

/-- Derived (LOG_57). -/
theorem not_P_69_left_R_165 : ¬ P_69.left R_165 := by
  have h0 : ¬ P_86.left R_165 := not_P_86_left_R_165
  have t0 := T_57 (R := R_165)
  tauto

/-- Derived (LOG_273). -/
theorem not_P_85_left_R_165 : ¬ P_85.left R_165 := by
  have h0 : ¬ P_69.left R_165 := not_P_69_left_R_165
  have h1 : P_8 R_165 := P_8_R_165
  have t0m := T_273 (R := R_165ᵐᵒᵖ)
  have s8 := SymmetricRingProperty.symmetric_iff' R_165 P_8
  have o69 := RingProperty.left_iff_right_op (P := P_69) R_165
  have o85 := RingProperty.left_iff_right_op (P := P_85) R_165
  tauto

end DartLean
