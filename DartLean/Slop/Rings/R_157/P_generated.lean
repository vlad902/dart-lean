module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_109
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingTheorems.T_76
public import DartLean.Slop.Rings.R_157.Def
public import DartLean.Slop.Rings.R_157.Properties

@[expose] public section

/-! # Derived facts for `R_157` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_76). -/
theorem P_19_R_157 : P_19 R_157 := by
  have h0 : P_18 R_157 := P_18_R_157
  have t0 := T_76 (R := R_157)
  tauto

/-- Derived (LOG_109). -/
theorem P_63_both_R_157 : (P_63.left R_157 ∧ P_63.right R_157) := by
  have h0 : P_43 R_157 := P_43_R_157
  have t0 := T_109 (R := R_157)
  tauto

/-- Derived (std). -/
theorem P_63_left_R_157 : P_63.left R_157 := by
  have h0 : (P_63.left R_157 ∧ P_63.right R_157) := P_63_both_R_157
  tauto

end DartLean
