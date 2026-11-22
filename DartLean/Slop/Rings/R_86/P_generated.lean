module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingTheorems.T_14
public import DartLean.RingTheorems.T_161
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingTheorems.T_25
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_76
public import DartLean.Slop.Rings.R_86.Def
public import DartLean.Slop.Rings.R_86.Properties

@[expose] public section

/-! # Derived facts for `R_86` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_256). -/
theorem not_P_19_R_86 : ¬ P_19 R_86 := by
  have h0 : ¬ P_79.left R_86 := not_P_79_left_R_86
  have t0 := T_256 (R := R_86)
  tauto

/-- Derived (LOG_76). -/
theorem not_P_18_R_86 : ¬ P_18 R_86 := by
  have h0 : ¬ P_19 R_86 := not_P_19_R_86
  have t0 := T_76 (R := R_86)
  tauto

/-- Derived (LOG_25). -/
theorem not_P_5_R_86 : ¬ P_5 R_86 := by
  have h0 : ¬ P_18 R_86 := not_P_18_R_86
  have t0 := T_25 (R := R_86)
  tauto

/-- Derived (LOG_161). -/
theorem not_P_4_R_86 : ¬ P_4 R_86 := by
  have h0 : ¬ P_5 R_86 := not_P_5_R_86
  have t0 := T_161 (R := R_86)
  tauto

/-- Derived (LOG_14). -/
theorem not_P_2_R_86 : ¬ P_2 R_86 := by
  have h0 : ¬ P_4 R_86 := not_P_4_R_86
  have t0 := T_14 (R := R_86)
  tauto

end DartLean
