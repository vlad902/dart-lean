module

public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_109
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_572
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_11.Properties

@[expose] public section

/-! # Derived facts for `R_11` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_109). -/
theorem P_63_both_R_11 (prm : R_11.Param) : (P_63.left (R_11 prm) ∧ P_63.right (R_11 prm)) := by
  have h0 : P_43 (R_11 prm) := P_43_R_11 prm
  have t0 := T_109 (R := (R_11 prm))
  tauto

/-- Derived (std). -/
theorem P_63_right_R_11 (prm : R_11.Param) : P_63.right (R_11 prm) := by
  have h0 : (P_63.left (R_11 prm) ∧ P_63.right (R_11 prm)) := P_63_both_R_11 prm
  tauto

/-- Derived (std). -/
theorem P_63_either_R_11 (prm : R_11.Param) : (P_63.left (R_11 prm) ∨ P_63.right (R_11 prm)) := by
  have h0 : P_63.right (R_11 prm) := P_63_right_R_11 prm
  tauto

/-- Derived (LOG_8). -/
theorem P_20_R_11 (prm : R_11.Param) : P_20 (R_11 prm) := by
  have h0 : (P_63.left (R_11 prm) ∨ P_63.right (R_11 prm)) := P_63_either_R_11 prm
  have t0 := T_8 (R := (R_11 prm))
  tauto

/-- Derived (LOG_94). -/
theorem P_82_both_R_11 (prm : R_11.Param) : (P_82.left (R_11 prm) ∧ P_82.right (R_11 prm)) := by
  have h0 : P_20 (R_11 prm) := P_20_R_11 prm
  have t0 := T_94 (R := (R_11 prm))
  tauto

/-- Derived (std). -/
theorem P_82_left_R_11 (prm : R_11.Param) : P_82.left (R_11 prm) := by
  have h0 : (P_82.left (R_11 prm) ∧ P_82.right (R_11 prm)) := P_82_both_R_11 prm
  tauto

/-- Derived (LOG_551). -/
theorem P_177_right_R_11 (prm : R_11.Param) : P_177.right (R_11 prm) := by
  have h0 : P_82.left (R_11 prm) := P_82_left_R_11 prm
  have t0 := T_551 (R := (R_11 prm))
  tauto

/-- Derived (LOG_552). -/
theorem P_101_right_R_11 (prm : R_11.Param) : P_101.right (R_11 prm) := by
  have h0 : P_177.right (R_11 prm) := P_177_right_R_11 prm
  have t0 := T_552 (R := (R_11 prm))
  tauto

/-- Derived (LOG_156). -/
theorem P_100_right_R_11 (prm : R_11.Param) : P_100.right (R_11 prm) := by
  have h0 : P_101.right (R_11 prm) := P_101_right_R_11 prm
  have t0m := T_156 (R := (R_11 prm)ᵐᵒᵖ)
  have o100 := RingProperty.left_iff_right_op (P := P_100) (R_11 prm)
  have o101 := RingProperty.left_iff_right_op (P := P_101) (R_11 prm)
  tauto

/-- Derived (LOG_572). -/
theorem P_5_R_11 (prm : R_11.Param) : P_5 (R_11 prm) := by
  have h0 : P_100.right (R_11 prm) := P_100_right_R_11 prm
  have h1 : P_3 (R_11 prm) := P_3_R_11 prm
  have t0m := T_572 (R := (R_11 prm)ᵐᵒᵖ)
  have s3 := SymmetricRingProperty.symmetric_iff' (R_11 prm) P_3
  have s5 := SymmetricRingProperty.symmetric_iff' (R_11 prm) P_5
  have o100 := RingProperty.left_iff_right_op (P := P_100) (R_11 prm)
  tauto

end DartLean
