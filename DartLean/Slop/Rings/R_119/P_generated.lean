module

public import DartLean.Slop.Rings.R_119.Properties
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.Rings.R_119.Def

@[expose] public section

/-! # Derived facts for `R_119` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_146). -/
theorem not_P_40_R_119 : ¬ P_40 R_119 := by
  have h0 : ¬ P_41 R_119 := not_P_41_R_119
  have t0 := T_146 (R := R_119)
  tauto

end DartLean
