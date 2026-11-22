module

public import DartLean.RingProperties.P_60.Def
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.RingTheorems.T_310
public import DartLean.Slop.Rings.R_2.Properties

@[expose] public section

/-! # Derived facts for `R_2` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_310). -/
theorem P_60_R_2 : P_60 R_2 := by
  have h0 : P_58 R_2 := P_58_R_2
  have t0 := T_310 (R := R_2)
  tauto

end DartLean
