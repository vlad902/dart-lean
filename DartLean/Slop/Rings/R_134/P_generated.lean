module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100270
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.Rings.R_134.Def
public import DartLean.Slop.Rings.R_134.Properties

@[expose] public section

/-! # Derived facts for `R_134` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_96_either_R_134 : (P_96.left R_134 ∨ P_96.right R_134) := by
  have h0 : P_96.right R_134 := P_96_right_R_134
  tauto

/-- Derived (LOG_150). -/
theorem P_97_both_R_134 : (P_97.left R_134 ∧ P_97.right R_134) := by
  have h0 : P_21 R_134 := P_21_R_134
  have t0 := T_150 (R := R_134)
  tauto

/-- Derived (std). -/
theorem P_97_left_R_134 : P_97.left R_134 := by
  have h0 : (P_97.left R_134 ∧ P_97.right R_134) := P_97_both_R_134
  tauto

/-- Derived (std). -/
theorem P_97_either_R_134 : (P_97.left R_134 ∨ P_97.right R_134) := by
  have h0 : P_97.left R_134 := P_97_left_R_134
  tauto

/-- Derived (LOG_153). -/
theorem P_22_R_134 : P_22 R_134 := by
  have h0 : (P_97.left R_134 ∨ P_97.right R_134) := P_97_either_R_134
  have t0 := T_153 (R := R_134)
  tauto

/-- Derived (LOG_100406). -/
theorem P_33_R_134 : P_33 R_134 := by
  have h0 : (P_96.left R_134 ∨ P_96.right R_134) := P_96_either_R_134
  have h1 : P_22 R_134 := P_22_R_134
  have t0 := T_100406 (R := R_134)
  tauto

/-- Derived (LOG_10). -/
theorem P_86_right_R_134 : P_86.right R_134 := by
  have h0 : P_64.right R_134 := P_64_right_R_134
  have t0m := T_10 (R := R_134ᵐᵒᵖ)
  have o64 := RingProperty.left_iff_right_op (P := P_64) R_134
  have o86 := RingProperty.left_iff_right_op (P := P_86) R_134
  tauto

/-- Derived (LOG_100270/LOG_2). -/
theorem P_34_R_134 : P_34 R_134 := by
  have h0 : P_33 R_134 := P_33_R_134
  have h1 : P_86.right R_134 := P_86_right_R_134
  have t0 := T_100270 (R := R_134)
  have t1 := T_100270_2 (R := R_134)
  tauto

end DartLean
