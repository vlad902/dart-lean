module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingTheorems.T_100851
public import DartLean.Slop.RingTheorems.T_209
public import DartLean.Slop.Rings.R_23.Def
public import DartLean.Slop.Rings.R_23.P_1
public import DartLean.Slop.Rings.R_23.P_155

@[expose] public section

/-! # Derived facts for `R_23` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_209). -/
theorem P_51_R_23 : P_51 R_23 := by
  have h0 : P_1 R_23 := P_1_R_23
  have t0 := T_209 (R := R_23)
  tauto

/-- Derived (LOG_100851). -/
theorem P_34_R_23 : P_34 R_23 := by
  have h0 : P_51 R_23 := P_51_R_23
  have h1 : P_155 R_23 := P_155_R_23
  have t0 := T_100851 (R := R_23)
  tauto

end DartLean
