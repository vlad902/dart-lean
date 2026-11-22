module

public import DartLean.RingProperties.P_127.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingTheorems.T_100102
public import DartLean.Slop.RingTheorems.T_100440
public import DartLean.Slop.RingTheorems.T_100898
public import DartLean.Slop.RingTheorems.T_314
public import DartLean.Slop.Rings.R_193.Def
public import DartLean.Slop.Rings.R_193.Properties

@[expose] public section

/-! # Derived facts for `R_193` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_100898). -/
theorem not_P_111_R_193 : ¬ P_111 R_193 := by
  have h0 : ¬ P_166 R_193 := not_P_166_R_193
  have t0 := T_100898 (R := R_193)
  tauto

/-- Derived (LOG_100440). -/
theorem not_P_122_R_193 : ¬ P_122 R_193 := by
  have h0 : ¬ P_111 R_193 := not_P_111_R_193
  have h1 : P_112 R_193 := P_112_R_193
  have t0 := T_100440 (R := R_193)
  tauto

/-- Derived (LOG_286). -/
theorem not_P_130_R_193 : ¬ P_130 R_193 := by
  have h0 : ¬ P_122 R_193 := not_P_122_R_193
  have t0 := T_286 (R := R_193)
  tauto

/-- Derived (LOG_314). -/
theorem P_127_R_193 : P_127 R_193 := by
  have h0 : P_112 R_193 := P_112_R_193
  have t0 := T_314 (R := R_193)
  tauto

/-- Derived (LOG_100102). -/
theorem not_P_64_both_R_193 : ¬ (P_64.left R_193 ∧ P_64.right R_193) := by
  have h0 : ¬ P_130 R_193 := not_P_130_R_193
  have h1 : P_127 R_193 := P_127_R_193
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_193) (P_1_R_193)
  have t0 := T_100102 (R := R_193)
  tauto

/-- Derived (std). -/
theorem not_P_64_left_R_193 : ¬ P_64.left R_193 := by
  have h0 : P_1 R_193 := P_1_R_193
  have h1 : ¬ (P_64.left R_193 ∧ P_64.right R_193) := not_P_64_both_R_193
  have c64 := fun hc : P_1 R_193 => RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_193) hc
  tauto

end DartLean
