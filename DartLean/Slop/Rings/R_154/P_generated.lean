module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.Rings.R_154.Def
public import DartLean.Slop.Rings.R_154.Properties

@[expose] public section

/-! # Derived facts for `R_154` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_84_either_R_154 : (P_84.left R_154 ∨ P_84.right R_154) := by
  have h0 : P_84.right R_154 := P_84_right_R_154
  tauto

/-- Derived (LOG_112). -/
theorem P_32_R_154 : P_32 R_154 := by
  have h0 : (P_84.left R_154 ∨ P_84.right R_154) := P_84_either_R_154
  have t0 := T_112 (R := R_154)
  tauto

/-- Derived (LOG_195). -/
theorem P_34_R_154 : P_34 R_154 := by
  have h0 : P_32 R_154 := P_32_R_154
  have t0 := T_195 (R := R_154)
  tauto

end DartLean
