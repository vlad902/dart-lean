module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_372
public import DartLean.Slop.Rings.R_55.Def
public import DartLean.Slop.Rings.R_55.Properties

@[expose] public section

/-! # Derived facts for `R_55` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_372). -/
theorem P_8_R_55 : P_8 R_55 := by
  have h0 : P_145 R_55 := P_145_R_55
  have t0 := T_372 (R := R_55)
  tauto

/-- Derived (LOG_103). -/
theorem not_P_26_R_55 : ¬ P_26 R_55 := by
  have h0 : ¬ P_25 R_55 := not_P_25_R_55
  have h1 : P_24 R_55 := P_24_R_55
  have t0 := T_103 (R := R_55)
  tauto

end DartLean
