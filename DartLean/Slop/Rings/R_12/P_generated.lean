module

public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.RingTheorems.T_107
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingTheorems.T_100139
public import DartLean.Slop.RingTheorems.T_100180
public import DartLean.Slop.RingTheorems.T_100420
public import DartLean.Slop.RingTheorems.T_100632
public import DartLean.Slop.RingTheorems.T_100651
public import DartLean.Slop.RingTheorems.T_100820
public import DartLean.Slop.RingTheorems.T_100828
public import DartLean.Slop.RingTheorems.T_100831
public import DartLean.Slop.RingTheorems.T_100883
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_206
public import DartLean.Slop.RingTheorems.T_207
public import DartLean.Slop.RingTheorems.T_262
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Rings.R_12.P_3
public import DartLean.Slop.Rings.R_12.P_51

@[expose] public section

/-! # Derived facts for `R_12` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_206). -/
theorem P_29_R_12 (prm : R_12.Param) : P_29 (R_12 prm) := by
  have h0 : P_3 (R_12 prm) := P_3_R_12 prm
  have t0 := T_206 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100820). -/
theorem P_30_R_12 (prm : R_12.Param) : P_30 (R_12 prm) := by
  have h0 : P_29 (R_12 prm) := P_29_R_12 prm
  have h1 : P_51 (R_12 prm) := P_51_R_12 prm
  have t0 := T_100820 (R := (R_12 prm))
  tauto

/-- Derived (LOG_262). -/
theorem P_24_R_12 (prm : R_12.Param) : P_24 (R_12 prm) := by
  have h0 : P_30 (R_12 prm) := P_30_R_12 prm
  have t0 := T_262 (R := (R_12 prm))
  tauto

/-- Derived (LOG_206). -/
theorem P_6_R_12 (prm : R_12.Param) : P_6 (R_12 prm) := by
  have h0 : P_3 (R_12 prm) := P_3_R_12 prm
  have t0 := T_206 (R := (R_12 prm))
  tauto

/-- Derived (LOG_189). -/
theorem P_5_R_12 (prm : R_12.Param) : P_5 (R_12 prm) := by
  have h0 : P_24 (R_12 prm) := P_24_R_12 prm
  have h1 : P_6 (R_12 prm) := P_6_R_12 prm
  have t0 := T_189 (R := (R_12 prm))
  tauto

/-- Derived (LOG_207). -/
theorem P_4_R_12 (prm : R_12.Param) : P_4 (R_12 prm) := by
  have h0 : P_6 (R_12 prm) := P_6_R_12 prm
  have h1 : P_30 (R_12 prm) := P_30_R_12 prm
  have t0 := T_207 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100883). -/
theorem P_7_R_12 (prm : R_12.Param) : P_7 (R_12 prm) := by
  have h0 : P_4 (R_12 prm) := P_4_R_12 prm
  have t0 := T_100883 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100180). -/
theorem P_42_R_12 (prm : R_12.Param) : P_42 (R_12 prm) := by
  have h0 : P_51 (R_12 prm) := P_51_R_12 prm
  have t0 := T_100180 (R := (R_12 prm))
  tauto

/-- Derived (LOG_107). -/
theorem P_41_R_12 (prm : R_12.Param) : P_41 (R_12 prm) := by
  have h0 : P_42 (R_12 prm) := P_42_R_12 prm
  have t0 := T_107 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100831). -/
theorem P_100_right_R_12 (prm : R_12.Param) : P_100.right (R_12 prm) := by
  have h0 : P_4 (R_12 prm) := P_4_R_12 prm
  have t0m := T_100831 (R := (R_12 prm)ᵐᵒᵖ)
  have s4 := SymmetricRingProperty.symmetric_iff' (R_12 prm) P_4
  have o100 := RingProperty.left_iff_right_op (P := P_100) (R_12 prm)
  tauto

/-- Derived (LOG_100651). -/
theorem P_81_right_R_12 (prm : R_12.Param) : P_81.right (R_12 prm) := by
  have h0 : P_30 (R_12 prm) := P_30_R_12 prm
  have h1 : P_100.right (R_12 prm) := P_100_right_R_12 prm
  have t0m := T_100651 (R := (R_12 prm)ᵐᵒᵖ)
  have s30 := SymmetricRingProperty.symmetric_iff' (R_12 prm) P_30
  have o81 := RingProperty.left_iff_right_op (P := P_81) (R_12 prm)
  have o100 := RingProperty.left_iff_right_op (P := P_100) (R_12 prm)
  tauto

/-- Derived (LOG_100632). -/
theorem P_83_left_R_12 (prm : R_12.Param) : P_83.left (R_12 prm) := by
  have h0 : P_41 (R_12 prm) := P_41_R_12 prm
  have h1 : P_81.right (R_12 prm) := P_81_right_R_12 prm
  have t0m := T_100632 (R := (R_12 prm)ᵐᵒᵖ)
  have s41 := SymmetricRingProperty.symmetric_iff' (R_12 prm) P_41
  have o81 := RingProperty.left_iff_right_op (P := P_81) (R_12 prm)
  have o83 := RingProperty.left_iff_right_op (P := P_83) (R_12 prm)
  tauto

/-- Derived (LOG_593). -/
theorem P_39_R_12 (prm : R_12.Param) : P_39 (R_12 prm) := by
  have h0 : P_24 (R_12 prm) := P_24_R_12 prm
  have t0 := T_593 (R := (R_12 prm))
  grind

/-- Derived (LOG_100828). -/
theorem P_20_R_12 (prm : R_12.Param) : P_20 (R_12 prm) := by
  have h0 : P_7 (R_12 prm) := P_7_R_12 prm
  have h1 : P_83.left (R_12 prm) := P_83_left_R_12 prm
  have h2 : P_39 (R_12 prm) := P_39_R_12 prm
  have t0 := T_100828 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100420). -/
theorem P_107_both_R_12 (prm : R_12.Param) : (P_107.left (R_12 prm) ∧ P_107.right (R_12 prm)) := by
  have h0 : P_3 (R_12 prm) := P_3_R_12 prm
  have t0 := T_100420 (R := (R_12 prm))
  tauto

/-- Derived (std). -/
theorem P_107_left_R_12 (prm : R_12.Param) : P_107.left (R_12 prm) := by
  have h0 : (P_107.left (R_12 prm) ∧ P_107.right (R_12 prm)) := P_107_both_R_12 prm
  tauto

/-- Derived (LOG_463). -/
theorem P_80_left_R_12 (prm : R_12.Param) : P_80.left (R_12 prm) := by
  have h0 : P_20 (R_12 prm) := P_20_R_12 prm
  have h1 : P_107.left (R_12 prm) := P_107_left_R_12 prm
  have t0 := T_463 (R := (R_12 prm))
  tauto

/-- Derived (LOG_100139). -/
theorem P_106_left_R_12 (prm : R_12.Param) : P_106.left (R_12 prm) := by
  have h0 : P_80.left (R_12 prm) := P_80_left_R_12 prm
  have t0m := T_100139 (R := (R_12 prm)ᵐᵒᵖ)
  have o80 := RingProperty.left_iff_right_op (P := P_80) (R_12 prm)
  have o106 := RingProperty.left_iff_right_op (P := P_106) (R_12 prm)
  grind

end DartLean
