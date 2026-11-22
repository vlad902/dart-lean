module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingTheorems.T_100688
public import DartLean.Slop.RingTheorems.T_492
public import DartLean.Slop.RingTheorems.T_504
public import DartLean.Slop.RingTheorems.T_539
public import DartLean.Slop.RingTheorems.T_542
public import DartLean.Slop.RingTheorems.T_543
public import DartLean.Slop.Rings.R_145.Def
public import DartLean.Slop.Rings.R_145.P_142
public import DartLean.Slop.Rings.R_145.P_167

@[expose] public section

/-! # Derived facts for `R_145` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_539). -/
theorem P_175_R_145 (prm : R_145.Param) : P_175 (R_145 prm) := by
  have h0 : P_167 (R_145 prm) := P_167_R_145 prm
  have t0 := T_539 (R := (R_145 prm))
  tauto

/-- Derived (LOG_542). -/
theorem P_159_R_145 (prm : R_145.Param) : P_159 (R_145 prm) := by
  have h0 : P_175 (R_145 prm) := P_175_R_145 prm
  have t0 := T_542 (R := (R_145 prm))
  tauto

/-- Derived (LOG_492). -/
theorem P_1_R_145 (prm : R_145.Param) : P_1 (R_145 prm) := by
  have h0 : P_159 (R_145 prm) := P_159_R_145 prm
  have t0 := T_492 (R := (R_145 prm))
  tauto

/-- Derived (LOG_100688). -/
theorem P_24_R_145 (prm : R_145.Param) : P_24 (R_145 prm) := by
  have h0 : P_1 (R_145 prm) := P_1_R_145 prm
  have h1 : P_167 (R_145 prm) := P_167_R_145 prm
  have h2 : P_142 (R_145 prm) := P_142_R_145 prm
  have t0 := T_100688 (R := (R_145 prm))
  tauto

/-- Derived (LOG_543). -/
theorem P_38_R_145 (prm : R_145.Param) : P_38 (R_145 prm) := by
  have h0 : P_175 (R_145 prm) := P_175_R_145 prm
  have t0 := T_543 (R := (R_145 prm))
  grind

/-- Derived (LOG_504). -/
theorem P_168_R_145 (prm : R_145.Param) : P_168 (R_145 prm) := by
  have h0 : P_167 (R_145 prm) := P_167_R_145 prm
  have t0 := T_504 (R := (R_145 prm))
  tauto

end DartLean
