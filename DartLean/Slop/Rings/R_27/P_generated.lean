module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_160.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.RingTheorems.T_500
public import DartLean.RingTheorems.T_523
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingTheorems.T_100327
public import DartLean.Slop.RingTheorems.T_100389
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_334
public import DartLean.Slop.RingTheorems.T_495
public import DartLean.Slop.RingTheorems.T_524
public import DartLean.Slop.Rings.R_27.Def
public import DartLean.Slop.Rings.R_27.Properties

@[expose] public section

/-! # Derived facts for `R_27` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_495). -/
theorem P_160_R_27 : P_160 R_27 := by
  have h0 : P_161 R_27 := P_161_R_27
  have t0 := T_495 (R := R_27)
  tauto

/-- Derived (LOG_523). -/
theorem P_172_R_27 : P_172 R_27 := by
  have h0 : P_160 R_27 := P_160_R_27
  have t0 := T_523 (R := R_27)
  tauto

/-- Derived (LOG_524). -/
theorem P_173_R_27 : P_173 R_27 := by
  have h0 : P_172 R_27 := P_172_R_27
  have t0 := T_524 (R := R_27)
  tauto

/-- Derived (LOG_334). -/
theorem P_1_R_27 : P_1 R_27 := by
  have h0 : P_173 R_27 := P_173_R_27
  have t0 := T_334 (R := R_27)
  tauto

/-- Derived (LOG_500). -/
theorem P_65_both_R_27 : (P_65.left R_27 ∧ P_65.right R_27) := by
  have h0 : P_160 R_27 := P_160_R_27
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_27) (P_1_R_27)
  have t0 := T_500 (R := R_27)
  tauto

/-- Derived (LOG_528). -/
theorem P_76_both_R_27 : (P_76.left R_27 ∧ P_76.right R_27) := by
  have h0 : P_173 R_27 := P_173_R_27
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_27) (P_1_R_27)
  have t0 := T_528 (R := R_27)
  tauto

/-- Derived (std). -/
theorem P_76_right_R_27 : P_76.right R_27 := by
  have h0 : (P_76.left R_27 ∧ P_76.right R_27) := P_76_both_R_27
  grind

/-- Derived (LOG_71). -/
theorem P_77_right_R_27 : P_77.right R_27 := by
  have h0 : P_76.right R_27 := P_76_right_R_27
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_27) (P_1_R_27)
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_27) (P_1_R_27)
  have t0 := T_71 (R := R_27)
  tauto

/-- Derived (std). -/
theorem P_77_either_R_27 : (P_77.left R_27 ∨ P_77.right R_27) := by
  have h0 : P_77.right R_27 := P_77_right_R_27
  tauto

/-- Derived (LOG_75). -/
theorem P_25_R_27 : P_25 R_27 := by
  have h0 : (P_77.left R_27 ∨ P_77.right R_27) := P_77_either_R_27
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_27) (P_1_R_27)
  have t0 := T_75 (R := R_27)
  tauto

/-- Derived (LOG_103). -/
theorem P_24_R_27 : P_24 R_27 := by
  have h0 : P_25 R_27 := P_25_R_27
  have t0 := T_103 (R := R_27)
  tauto

/-- Derived (LOG_100327/LOG_2). -/
theorem P_145_R_27 : P_145 R_27 := by
  have h0 : P_1 R_27 := P_1_R_27
  have h1 : (P_65.left R_27 ∧ P_65.right R_27) := P_65_both_R_27
  have h2 : P_24 R_27 := P_24_R_27
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_27) (P_1_R_27)
  have t0 := T_100327 (R := R_27)
  have t1 := T_100327_2 (R := R_27)
  tauto

/-- Derived (LOG_100389). -/
theorem P_142_R_27 : P_142 R_27 := by
  have h0 : P_145 R_27 := P_145_R_27
  have t0 := T_100389 (R := R_27)
  tauto

end DartLean
