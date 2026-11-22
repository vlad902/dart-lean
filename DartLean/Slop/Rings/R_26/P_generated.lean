module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_100258
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.Rings.R_26.Def
public import DartLean.Slop.Rings.R_26.Properties

@[expose] public section

/-! # Derived facts for `R_26` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_96_either_R_26 : (P_96.left R_26 ∨ P_96.right R_26) := by
  have h0 : P_96.right R_26 := P_96_right_R_26
  tauto

/-- Derived (LOG_150). -/
theorem P_97_both_R_26 : (P_97.left R_26 ∧ P_97.right R_26) := by
  have h0 : P_21 R_26 := P_21_R_26
  have t0 := T_150 (R := R_26)
  tauto

/-- Derived (std). -/
theorem P_97_left_R_26 : P_97.left R_26 := by
  have h0 : (P_97.left R_26 ∧ P_97.right R_26) := P_97_both_R_26
  tauto

/-- Derived (std). -/
theorem P_97_either_R_26 : (P_97.left R_26 ∨ P_97.right R_26) := by
  have h0 : P_97.left R_26 := P_97_left_R_26
  tauto

/-- Derived (LOG_153). -/
theorem P_22_R_26 : P_22 R_26 := by
  have h0 : (P_97.left R_26 ∨ P_97.right R_26) := P_97_either_R_26
  have t0 := T_153 (R := R_26)
  tauto

/-- Derived (LOG_100406). -/
theorem P_33_R_26 : P_33 R_26 := by
  have h0 : (P_96.left R_26 ∨ P_96.right R_26) := P_96_either_R_26
  have h1 : P_22 R_26 := P_22_R_26
  have t0 := T_100406 (R := R_26)
  tauto

/-- Derived (LOG_10). -/
theorem P_86_right_R_26 : P_86.right R_26 := by
  have h0 : P_64.right R_26 := P_64_right_R_26
  have t0m := T_10 (R := R_26ᵐᵒᵖ)
  have o64 := RingProperty.left_iff_right_op (P := P_64) R_26
  have o86 := RingProperty.left_iff_right_op (P := P_86) R_26
  tauto

/-- Derived (LOG_116). -/
theorem P_85_right_R_26 : P_85.right R_26 := by
  have h0 : P_86.right R_26 := P_86_right_R_26
  have t0 := T_116 (R := R_26)
  grind

/-- Derived (LOG_100078). -/
theorem P_90_right_R_26 : P_90.right R_26 := by
  have h0 : P_73.right R_26 := P_73_right_R_26
  have h1 : P_85.right R_26 := P_85_right_R_26
  have t0 := T_100078 (R := R_26)
  tauto

/-- Derived (LOG_120). -/
theorem P_89_left_R_26 : P_89.left R_26 := by
  have h0 : P_90.right R_26 := P_90_right_R_26
  have t0m := T_120 (R := R_26ᵐᵒᵖ)
  have o89 := RingProperty.left_iff_right_op (P := P_89) R_26
  have o90 := RingProperty.left_iff_right_op (P := P_90) R_26
  tauto

/-- Derived (LOG_116). -/
theorem P_89_right_R_26 : P_89.right R_26 := by
  have h0 : P_86.right R_26 := P_86_right_R_26
  have t0 := T_116 (R := R_26)
  tauto

/-- Derived (std). -/
theorem P_89_both_R_26 : (P_89.left R_26 ∧ P_89.right R_26) := by
  have h0 : P_89.left R_26 := P_89_left_R_26
  have h1 : P_89.right R_26 := P_89_right_R_26
  tauto

/-- Derived (LOG_100258/LOG_2). -/
theorem P_34_R_26 : P_34 R_26 := by
  have h0 : P_33 R_26 := P_33_R_26
  have h1 : (P_89.left R_26 ∧ P_89.right R_26) := P_89_both_R_26
  have t0 := T_100258 (R := R_26)
  have t1 := T_100258_2 (R := R_26)
  tauto

end DartLean
