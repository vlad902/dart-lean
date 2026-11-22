module

public import DartLean.RingProperties.P_116.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingTheorems.T_308
public import DartLean.Slop.RingTheorems.T_317
public import DartLean.Slop.RingTheorems.T_318
public import DartLean.Slop.RingTheorems.T_352
public import DartLean.Slop.Rings.R_136.Def
public import DartLean.Slop.Rings.R_136.Properties

@[expose] public section

/-! # Derived facts for `R_136` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_318). -/
theorem P_116_R_136 (prm : R_136.Param) : P_116 (R_136 prm) := by
  have h0 : P_115 (R_136 prm) := P_115_R_136 prm
  have t0 := T_318 (R := (R_136 prm))
  tauto

/-- Derived (LOG_317). -/
theorem P_121_R_136 (prm : R_136.Param) : P_121 (R_136 prm) := by
  have h0 : P_115 (R_136 prm) := P_115_R_136 prm
  have t0 := T_317 (R := (R_136 prm))
  tauto

/-- Derived (LOG_308). -/
theorem P_117_R_136 (prm : R_136.Param) : P_117 (R_136 prm) := by
  have h0 : P_121 (R_136 prm) := P_121_R_136 prm
  have t0 := T_308 (R := (R_136 prm))
  tauto

/-- Derived (LOG_352). -/
theorem P_64_both_R_136 (prm : R_136.Param) : (P_64.left (R_136 prm) ∧ P_64.right (R_136 prm)) := by
  have h0 : P_117 (R_136 prm) := P_117_R_136 prm
  have t0 := T_352 (R := (R_136 prm))
  tauto

/-- Derived (std). -/
theorem P_64_left_R_136 (prm : R_136.Param) : P_64.left (R_136 prm) := by
  have h0 : (P_64.left (R_136 prm) ∧ P_64.right (R_136 prm)) := P_64_both_R_136 prm
  tauto

end DartLean
