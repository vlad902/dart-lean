module

public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_109
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100422
public import DartLean.Slop.RingTheorems.T_100472
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_288
public import DartLean.Slop.RingTheorems.T_305
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.Rings.R_139.Def
public import DartLean.Slop.Rings.R_139.P_129
public import DartLean.Slop.Rings.R_139.Properties

@[expose] public section

/-! # Derived facts for `R_139` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_288). -/
theorem P_121_R_139 : P_121 R_139 := by
  have h0 : P_129 R_139 := P_129_R_139
  have t0 := T_288 (R := R_139)
  tauto

/-- Derived (LOG_109). -/
theorem P_63_both_R_139 : (P_63.left R_139 ∧ P_63.right R_139) := by
  have h0 : P_43 R_139 := P_43_R_139
  have t0 := T_109 (R := R_139)
  tauto

/-- Derived (std). -/
theorem P_63_right_R_139 : P_63.right R_139 := by
  have h0 : (P_63.left R_139 ∧ P_63.right R_139) := P_63_both_R_139
  tauto

/-- Derived (LOG_241). -/
theorem P_46_R_139 : P_46 R_139 := by
  have h0 : P_63.right R_139 := P_63_right_R_139
  have t0m := T_241 (R := R_139ᵐᵒᵖ)
  have s46 := SymmetricRingProperty.symmetric_iff' R_139 P_46
  have o63 := RingProperty.left_iff_right_op (P := P_63) R_139
  tauto

/-- Derived (LOG_361). -/
theorem P_23_R_139 : P_23 R_139 := by
  have h0 : P_129 R_139 := P_129_R_139
  have t0 := T_361 (R := R_139)
  tauto

/-- Derived (LOG_305). -/
theorem P_1_R_139 : P_1 R_139 := by
  have h0 : P_46 R_139 := P_46_R_139
  have h1 : P_121 R_139 := P_121_R_139
  have h2 : P_23 R_139 := P_23_R_139
  have t0 := T_305 (R := R_139)
  tauto

/-- Derived (LOG_100422). -/
theorem P_107_both_R_139 : (P_107.left R_139 ∧ P_107.right R_139) := by
  have h0 : P_121 R_139 := P_121_R_139
  have c107 := RingProperty.left_iff_right_of_isMulCommutative (P := P_107) (R := R_139) (P_1_R_139)
  have t0 := T_100422 (R := R_139)
  tauto

/-- Derived (std). -/
theorem P_107_right_R_139 : P_107.right R_139 := by
  have h0 : (P_107.left R_139 ∧ P_107.right R_139) := P_107_both_R_139
  tauto

/-- Derived (LOG_9). -/
theorem P_64_right_R_139 : P_64.right R_139 := by
  have h0 : P_63.right R_139 := P_63_right_R_139
  have c63 := RingProperty.left_iff_right_of_isMulCommutative (P := P_63) (R := R_139) (P_1_R_139)
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_139) (P_1_R_139)
  have t0 := T_9 (R := R_139)
  tauto

/-- Derived (LOG_10). -/
theorem P_86_right_R_139 : P_86.right R_139 := by
  have h0 : P_64.right R_139 := P_64_right_R_139
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_139) (P_1_R_139)
  have c86 := RingProperty.left_iff_right_of_isMulCommutative (P := P_86) (R := R_139) (P_1_R_139)
  have t0 := T_10 (R := R_139)
  tauto

/-- Derived (LOG_116). -/
theorem P_89_right_R_139 : P_89.right R_139 := by
  have h0 : P_86.right R_139 := P_86_right_R_139
  have c86 := RingProperty.left_iff_right_of_isMulCommutative (P := P_86) (R := R_139) (P_1_R_139)
  have c89 := RingProperty.left_iff_right_of_isMulCommutative (P := P_89) (R := R_139) (P_1_R_139)
  have t0 := T_116 (R := R_139)
  tauto

/-- Derived (std). -/
theorem P_63_either_R_139 : (P_63.left R_139 ∨ P_63.right R_139) := by
  have h0 : P_63.right R_139 := P_63_right_R_139
  tauto

/-- Derived (LOG_8). -/
theorem P_20_R_139 : P_20 R_139 := by
  have h0 : (P_63.left R_139 ∨ P_63.right R_139) := P_63_either_R_139
  have c63 := RingProperty.left_iff_right_of_isMulCommutative (P := P_63) (R := R_139) (P_1_R_139)
  have t0 := T_8 (R := R_139)
  tauto

/-- Derived (LOG_94). -/
theorem P_82_both_R_139 : (P_82.left R_139 ∧ P_82.right R_139) := by
  have h0 : P_20 R_139 := P_20_R_139
  have c82 := RingProperty.left_iff_right_of_isMulCommutative (P := P_82) (R := R_139) (P_1_R_139)
  have t0 := T_94 (R := R_139)
  tauto

/-- Derived (std). -/
theorem P_82_left_R_139 : P_82.left R_139 := by
  have h0 : (P_82.left R_139 ∧ P_82.right R_139) := P_82_both_R_139
  tauto

/-- Derived (LOG_551). -/
theorem P_177_right_R_139 : P_177.right R_139 := by
  have h0 : P_82.left R_139 := P_82_left_R_139
  have c82 := RingProperty.left_iff_right_of_isMulCommutative (P := P_82) (R := R_139) (P_1_R_139)
  have c177 := RingProperty.left_iff_right_of_isMulCommutative (P := P_177) (R := R_139) (P_1_R_139)
  have t0 := T_551 (R := R_139)
  tauto

/-- Derived (LOG_552). -/
theorem P_101_right_R_139 : P_101.right R_139 := by
  have h0 : P_177.right R_139 := P_177_right_R_139
  have c101 := RingProperty.left_iff_right_of_isMulCommutative (P := P_101) (R := R_139) (P_1_R_139)
  have c177 := RingProperty.left_iff_right_of_isMulCommutative (P := P_177) (R := R_139) (P_1_R_139)
  have t0 := T_552 (R := R_139)
  tauto

/-- Derived (LOG_100472). -/
theorem P_19_R_139 : P_19 R_139 := by
  have h0 : P_107.right R_139 := P_107_right_R_139
  have h1 : P_89.right R_139 := P_89_right_R_139
  have h2 : P_101.right R_139 := P_101_right_R_139
  have c89 := RingProperty.left_iff_right_of_isMulCommutative (P := P_89) (R := R_139) (P_1_R_139)
  have c101 := RingProperty.left_iff_right_of_isMulCommutative (P := P_101) (R := R_139) (P_1_R_139)
  have c107 := RingProperty.left_iff_right_of_isMulCommutative (P := P_107) (R := R_139) (P_1_R_139)
  have t0 := T_100472 (R := R_139)
  tauto

/-- Derived (LOG_256). -/
theorem P_79_left_R_139 : P_79.left R_139 := by
  have h0 : P_19 R_139 := P_19_R_139
  have c79 := RingProperty.left_iff_right_of_isMulCommutative (P := P_79) (R := R_139) (P_1_R_139)
  have t0 := T_256 (R := R_139)
  tauto

end DartLean
