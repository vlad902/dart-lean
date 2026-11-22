module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.Rings.R_22.Def
public import DartLean.Slop.Rings.R_22.Properties

@[expose] public section

/-! # Derived facts for `R_22` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_96_either_R_22 : (P_96.left R_22 ∨ P_96.right R_22) := by
  have h0 : P_96.right R_22 := P_96_right_R_22
  tauto

/-- Derived (LOG_150). -/
theorem P_97_both_R_22 : (P_97.left R_22 ∧ P_97.right R_22) := by
  have h0 : P_21 R_22 := P_21_R_22
  have t0 := T_150 (R := R_22)
  tauto

/-- Derived (std). -/
theorem P_97_left_R_22 : P_97.left R_22 := by
  have h0 : (P_97.left R_22 ∧ P_97.right R_22) := P_97_both_R_22
  tauto

/-- Derived (std). -/
theorem P_97_either_R_22 : (P_97.left R_22 ∨ P_97.right R_22) := by
  have h0 : P_97.left R_22 := P_97_left_R_22
  tauto

/-- Derived (LOG_153). -/
theorem P_22_R_22 : P_22 R_22 := by
  have h0 : (P_97.left R_22 ∨ P_97.right R_22) := P_97_either_R_22
  have t0 := T_153 (R := R_22)
  tauto

/-- Derived (LOG_100406). -/
theorem P_33_R_22 : P_33 R_22 := by
  have h0 : (P_96.left R_22 ∨ P_96.right R_22) := P_96_either_R_22
  have h1 : P_22 R_22 := P_22_R_22
  have t0 := T_100406 (R := R_22)
  tauto

/-- Derived (LOG_100691). -/
theorem P_34_R_22 : P_34 R_22 := by
  have h0 : P_33 R_22 := P_33_R_22
  have h1 : P_97.left R_22 := P_97_left_R_22
  have t0 := T_100691 (R := R_22)
  tauto

end DartLean
