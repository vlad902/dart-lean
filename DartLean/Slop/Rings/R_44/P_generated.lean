module

public import DartLean.Slop.Rings.R_44.Properties
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_100103
public import DartLean.Slop.RingTheorems.T_100445
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_251
public import DartLean.Slop.RingTheorems.T_26
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.Rings.R_44.Def

@[expose] public section

/-! # Derived facts for `R_44` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_120). -/
theorem not_P_90_right_R_44 : ¬ P_90.right R_44 := by
  have h0 : ¬ P_89.left R_44 := not_P_89_left_R_44
  have t0m := T_120 (R := R_44ᵐᵒᵖ)
  have o89 := RingProperty.left_iff_right_op (P := P_89) R_44
  have o90 := RingProperty.left_iff_right_op (P := P_90) R_44
  tauto

/-- Derived (LOG_100078). -/
theorem not_P_85_right_R_44 : ¬ P_85.right R_44 := by
  have h0 : ¬ P_90.right R_44 := not_P_90_right_R_44
  have h1 : P_73.right R_44 := P_73_right_R_44
  have t0 := T_100078 (R := R_44)
  tauto

/-- Derived (LOG_100445). -/
theorem not_P_77_right_R_44 : ¬ P_77.right R_44 := by
  have h0 : ¬ P_85.right R_44 := not_P_85_right_R_44
  have t0 := T_100445 (R := R_44)
  tauto

/-- Derived (std). -/
theorem not_P_77_both_R_44 : ¬ (P_77.left R_44 ∧ P_77.right R_44) := by
  have h0 : ¬ P_77.right R_44 := not_P_77_right_R_44
  tauto

/-- Derived (LOG_26). -/
theorem not_P_5_R_44 : ¬ P_5 R_44 := by
  have h0 : ¬ (P_77.left R_44 ∧ P_77.right R_44) := not_P_77_both_R_44
  have t0 := T_26 (R := R_44)
  tauto

/-- Derived (LOG_100103). -/
theorem not_P_81_right_R_44 : ¬ P_81.right R_44 := by
  have h0 : ¬ P_5 R_44 := not_P_5_R_44
  have h1 : P_73.right R_44 := P_73_right_R_44
  have t0 := T_100103 (R := R_44)
  tauto

/-- Derived (std). -/
theorem not_P_81_both_R_44 : ¬ (P_81.left R_44 ∧ P_81.right R_44) := by
  have h0 : ¬ P_81.right R_44 := not_P_81_right_R_44
  tauto

/-- Derived (LOG_251). -/
theorem not_P_20_R_44 : ¬ P_20 R_44 := by
  have h0 : ¬ (P_81.left R_44 ∧ P_81.right R_44) := not_P_81_both_R_44
  have h1 : P_23 R_44 := P_23_R_44
  have t0 := T_251 (R := R_44)
  tauto

/-- Derived (LOG_93). -/
theorem not_P_21_R_44 : ¬ P_21 R_44 := by
  have h0 : ¬ P_20 R_44 := not_P_20_R_44
  have h1 : P_24 R_44 := R_44.P_24_R_44
  have t0 := T_93 (R := R_44)
  tauto

end DartLean
