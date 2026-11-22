module

public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100094
public import DartLean.Slop.RingTheorems.T_115
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Slop.Rings.R_19.Properties

@[expose] public section

/-! # Derived facts for `R_19` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_100094). -/
theorem not_P_162_R_19 : ¬ P_162 R_19 := by
  have h0 : ¬ P_64.left R_19 := not_P_64_left_R_19
  have h1 : P_64.right R_19 := P_64_right_R_19
  have t0 := T_100094 (R := R_19)
  grind

/-- Derived (LOG_496). -/
theorem not_P_163_R_19 : ¬ P_163 R_19 := by
  have h0 : ¬ P_162 R_19 := not_P_162_R_19
  have t0 := T_496 (R := R_19)
  tauto

end DartLean
