module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingTheorems.T_100701
public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_39.P_71

@[expose] public section

/-! # Derived facts for `R_39` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_100701). -/
theorem not_P_24_R_39 (prm : R_39.Param) : ¬ P_24 (R_39 prm) := by
  have h0 : ¬ P_71.right (R_39 prm) := not_P_71_right_R_39 prm
  have h1 : P_71.left (R_39 prm) := P_71_left_R_39 prm
  have t0 := T_100701 (R := (R_39 prm))
  tauto

end DartLean
