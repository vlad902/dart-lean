module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingTheorems.T_100405
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_391
public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Rings.R_125.Properties

@[expose] public section

/-! # Derived facts for `R_125` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_82_either_R_125 : (P_82.left R_125 ∨ P_82.right R_125) := by
  have h0 : P_82.right R_125 := P_82_right_R_125
  tauto

/-- Derived (LOG_106). -/
theorem P_25_R_125 : P_25 R_125 := by
  have h0 : (P_82.left R_125 ∨ P_82.right R_125) := P_82_either_R_125
  have t0 := T_106 (R := R_125)
  tauto

/-- Derived (LOG_102). -/
theorem P_50_R_125 : P_50 R_125 := by
  have h0 : P_25 R_125 := P_25_R_125
  have t0 := T_102 (R := R_125)
  tauto

/-- Derived (LOG_131). -/
theorem P_47_R_125 : P_47 R_125 := by
  have h0 : P_50 R_125 := P_50_R_125
  have t0 := T_131 (R := R_125)
  tauto

/-- Derived (std). -/
theorem P_156_either_R_125 : (P_156.left R_125 ∨ P_156.right R_125) := by
  have h0 : P_156.left R_125 := P_156_left_R_125
  tauto

/-- Derived (LOG_100405). -/
theorem P_96_both_R_125 : (P_96.left R_125 ∧ P_96.right R_125) := by
  have h0 : P_47 R_125 := P_47_R_125
  have h1 : (P_156.left R_125 ∨ P_156.right R_125) := P_156_either_R_125
  have t0 := T_100405 (R := R_125)
  tauto

/-- Derived (std). -/
theorem P_96_right_R_125 : P_96.right R_125 := by
  have h0 : (P_96.left R_125 ∧ P_96.right R_125) := P_96_both_R_125
  tauto

/-- Derived (std). -/
theorem P_96_either_R_125 : (P_96.left R_125 ∨ P_96.right R_125) := by
  have h0 : P_96.right R_125 := P_96_right_R_125
  tauto

/-- Derived (LOG_391). -/
theorem P_45_R_125 : P_45 R_125 := by
  have h0 : P_82.right R_125 := P_82_right_R_125
  have t0 := T_391 (R := R_125)
  tauto

/-- Derived (LOG_100470/LOG_2). -/
theorem P_22_R_125 : P_22 R_125 := by
  have h0 : P_45 R_125 := P_45_R_125
  have h1 : P_96.right R_125 := P_96_right_R_125
  have t0 := T_100470 (R := R_125)
  have t1 := T_100470_2 (R := R_125)
  tauto

/-- Derived (LOG_100406). -/
theorem P_33_R_125 : P_33 R_125 := by
  have h0 : (P_96.left R_125 ∨ P_96.right R_125) := P_96_either_R_125
  have h1 : P_22 R_125 := P_22_R_125
  have t0 := T_100406 (R := R_125)
  tauto

/-- Derived (LOG_105). -/
theorem P_97_right_R_125 : P_97.right R_125 := by
  have h0 : P_82.right R_125 := P_82_right_R_125
  have t0m := T_105 (R := R_125ᵐᵒᵖ)
  have o82 := RingProperty.left_iff_right_op (P := P_82) R_125
  have o97 := RingProperty.left_iff_right_op (P := P_97) R_125
  tauto

/-- Derived (LOG_100691). -/
theorem P_34_R_125 : P_34 R_125 := by
  have h0 : P_33 R_125 := P_33_R_125
  have h1 : P_97.right R_125 := P_97_right_R_125
  have t0m := T_100691 (R := R_125ᵐᵒᵖ)
  have s33 := SymmetricRingProperty.symmetric_iff' R_125 P_33
  have s34 := SymmetricRingProperty.symmetric_iff' R_125 P_34
  have o97 := RingProperty.left_iff_right_op (P := P_97) R_125
  tauto

end DartLean
