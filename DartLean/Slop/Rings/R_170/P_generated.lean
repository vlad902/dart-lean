module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.Rings.R_170.Def
public import DartLean.Slop.Rings.R_170.P_63

@[expose] public section

/-! # Derived facts for `R_170` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem P_63_either_R_170 : (P_63.left R_170 ∨ P_63.right R_170) := by
  have h0 : P_63.right R_170 := P_63_right_R_170
  tauto

/-- Derived (LOG_8). -/
theorem P_20_R_170 : P_20 R_170 := by
  have h0 : (P_63.left R_170 ∨ P_63.right R_170) := P_63_either_R_170
  have t0 := T_8 (R := R_170)
  tauto

/-- Derived (LOG_93). -/
theorem P_21_R_170 : P_21 R_170 := by
  have h0 : P_20 R_170 := P_20_R_170
  have t0 := T_93 (R := R_170)
  tauto

end DartLean
