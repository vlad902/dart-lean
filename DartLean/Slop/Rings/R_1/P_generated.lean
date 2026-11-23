module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_204
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.Slop.RingTheorems.T_293
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.RingTheorems.T_600
public import DartLean.Slop.RingTheorems.T_601
public import DartLean.Slop.RingTheorems.T_63
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.Rings.R_1.P_124
public import DartLean.Slop.Rings.R_1.P_31
public import DartLean.Slop.Rings.R_1.P_65
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-! # Derived facts for `R_1` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_293). -/
theorem P_8_R_1 : P_8 R_1 := by
  have h0 : P_124 R_1 := P_124_R_1
  have t0 := T_293 (R := R_1)
  tauto

/-- Derived (LOG_63). -/
theorem P_37_R_1 : P_37 R_1 := by
  have h0 : P_8 R_1 := P_8_R_1
  have t0 := T_63 (R := R_1)
  grind

/-- Derived (LOG_132). -/
theorem not_P_50_R_1_gen : ¬ P_50 R_1 := by
  have h0 : ¬ P_31 R_1 := not_P_31_R_1
  have t0 := T_132 (R := R_1)
  tauto

/-- Derived (LOG_102). -/
theorem not_P_25_R_1 : ¬ P_25 R_1 := by
  have h0 : ¬ P_50 R_1 := not_P_50_R_1_gen
  have t0 := T_102 (R := R_1)
  tauto

/-- Derived (LOG_96). -/
theorem not_P_23_R_1 : ¬ P_23 R_1 := by
  have h0 : ¬ P_25 R_1 := not_P_25_R_1
  have t0 := T_96 (R := R_1)
  tauto

end DartLean
