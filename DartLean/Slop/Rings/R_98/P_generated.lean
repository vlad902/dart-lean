module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingTheorems.T_283
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_308
public import DartLean.Slop.RingTheorems.T_328
public import DartLean.Slop.RingTheorems.T_352
public import DartLean.Slop.RingTheorems.T_394
public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Rings.R_98.P_114
public import DartLean.Slop.Rings.R_98.P_116

@[expose] public section

/-! # Derived facts for `R_98` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_328). -/
theorem P_121_R_98 (prm : R_98.Param) : P_121 (R_98 prm) := by
  have h0 : P_116 (R_98 prm) := P_116_R_98 prm
  have t0 := T_328 (R := (R_98 prm))
  tauto

/-- Derived (LOG_308). -/
theorem P_117_R_98 (prm : R_98.Param) : P_117 (R_98 prm) := by
  have h0 : P_121 (R_98 prm) := P_121_R_98 prm
  have t0 := T_308 (R := (R_98 prm))
  tauto

/-- Derived (LOG_394). -/
theorem P_130_R_98 (prm : R_98.Param) : P_130 (R_98 prm) := by
  have h0 : P_114 (R_98 prm) := P_114_R_98 prm
  have t0 := T_394 (R := (R_98 prm))
  tauto

/-- Derived (LOG_286). -/
theorem P_122_R_98 (prm : R_98.Param) : P_122 (R_98 prm) := by
  have h0 : P_130 (R_98 prm) := P_130_R_98 prm
  have t0 := T_286 (R := (R_98 prm))
  tauto

/-- Derived (LOG_283). -/
theorem P_1_R_98 (prm : R_98.Param) : P_1 (R_98 prm) := by
  have h0 : P_122 (R_98 prm) := P_122_R_98 prm
  have t0 := T_283 (R := (R_98 prm))
  tauto

/-- Derived (LOG_352). -/
theorem P_64_both_R_98 (prm : R_98.Param) : (P_64.left (R_98 prm) ∧ P_64.right (R_98 prm)) := by
  have h0 : P_117 (R_98 prm) := P_117_R_98 prm
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := (R_98 prm)) (P_1_R_98 prm)
  have t0 := T_352 (R := (R_98 prm))
  tauto

/-- Derived (std). -/
theorem P_64_left_R_98 (prm : R_98.Param) : P_64.left (R_98 prm) := by
  have h0 : (P_64.left (R_98 prm) ∧ P_64.right (R_98 prm)) := P_64_both_R_98 prm
  tauto

end DartLean
