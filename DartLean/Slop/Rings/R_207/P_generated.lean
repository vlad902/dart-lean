module

public import DartLean.RingProperties.P_112.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingTheorems.T_100440
public import DartLean.Slop.RingTheorems.T_100898
public import DartLean.Slop.RingTheorems.T_283
public import DartLean.Slop.RingTheorems.T_394
public import DartLean.Slop.RingTheorems.T_599
public import DartLean.Slop.Rings.R_207.Def
public import DartLean.Slop.Rings.R_207.Properties

@[expose] public section

/-! # Derived facts for `R_207` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_394). -/
theorem P_130_R_207 : P_130 R_207 := by
  have h0 : P_114 R_207 := P_114_R_207
  have t0 := T_394 (R := R_207)
  tauto

/-- Derived (LOG_286). -/
theorem P_122_R_207 : P_122 R_207 := by
  have h0 : P_130 R_207 := P_130_R_207
  have t0 := T_286 (R := R_207)
  tauto

/-- Derived (LOG_283). -/
theorem P_1_R_207 : P_1 R_207 := by
  have h0 : P_122 R_207 := P_122_R_207
  have t0 := T_283 (R := R_207)
  tauto

/-- Derived (LOG_100898). -/
theorem not_P_111_R_207 : ¬ P_111 R_207 := by
  have h0 : ¬ P_166 R_207 := not_P_166_R_207
  have t0 := T_100898 (R := R_207)
  tauto

/-- Derived (LOG_100440). -/
theorem not_P_112_R_207 : ¬ P_112 R_207 := by
  have h0 : ¬ P_111 R_207 := not_P_111_R_207
  have h1 : P_122 R_207 := P_122_R_207
  have t0 := T_100440 (R := R_207)
  tauto

/-- Derived (LOG_283). -/
theorem P_8_R_207 : P_8 R_207 := by
  have h0 : P_122 R_207 := P_122_R_207
  have t0 := T_283 (R := R_207)
  tauto

/-- Derived (LOG_599). -/
theorem not_P_79_left_R_207 : ¬ P_79.left R_207 := by
  have h0 : ¬ P_112 R_207 := not_P_112_R_207
  have h1 : P_1 R_207 := P_1_R_207
  have h2 : P_8 R_207 := P_8_R_207
  have c79 := RingProperty.left_iff_right_of_isMulCommutative (P := P_79) (R := R_207) (P_1_R_207)
  have t0 := T_599 (R := R_207)
  tauto

/-- Derived (std). -/
theorem not_P_79_both_R_207 : ¬ (P_79.left R_207 ∧ P_79.right R_207) := by
  have h0 : ¬ P_79.left R_207 := not_P_79_left_R_207
  tauto

/-- Derived (LOG_100113). -/
theorem not_P_71_both_R_207 : ¬ (P_71.left R_207 ∧ P_71.right R_207) := by
  have h0 : ¬ (P_79.left R_207 ∧ P_79.right R_207) := not_P_79_both_R_207
  have h1 : P_1 R_207 := P_1_R_207
  have h2 : P_8 R_207 := P_8_R_207
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_207) (P_1_R_207)
  have c79 := RingProperty.left_iff_right_of_isMulCommutative (P := P_79) (R := R_207) (P_1_R_207)
  have t0 := T_100113 (R := R_207)
  tauto

/-- Derived (std). -/
theorem not_P_71_left_R_207 : ¬ P_71.left R_207 := by
  have h0 : P_1 R_207 := P_1_R_207
  have h1 : ¬ (P_71.left R_207 ∧ P_71.right R_207) := not_P_71_both_R_207
  have c71 := fun hc : P_1 R_207 => RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_207) hc
  tauto

end DartLean
