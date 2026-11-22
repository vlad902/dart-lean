module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingTheorems.T_397
public import DartLean.Slop.Rings.R_155.Def
public import DartLean.Slop.Rings.R_155.P_150

@[expose] public section

/-! # Derived facts for `R_155` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_397). -/
theorem P_23_R_155 : P_23 R_155 := by
  have h0 : P_150 R_155 := P_150_R_155
  have t0 := T_397 (R := R_155)
  tauto

end DartLean
