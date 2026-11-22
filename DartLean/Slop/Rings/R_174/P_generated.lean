module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingTheorems.T_68
public import DartLean.Slop.Rings.R_174.Def
public import DartLean.Slop.Rings.R_174.P_74

@[expose] public section

/-! # Derived facts for `R_174` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_74_either_R_174 : (P_74.left R_174 ∨ P_74.right R_174) := by
  have h0 : P_74.left R_174 := P_74_left_R_174
  tauto

/-- Derived (LOG_68). -/
theorem P_9_R_174 : P_9 R_174 := by
  have h0 : (P_74.left R_174 ∨ P_74.right R_174) := P_74_either_R_174
  have t0 := T_68 (R := R_174)
  grind

end DartLean
