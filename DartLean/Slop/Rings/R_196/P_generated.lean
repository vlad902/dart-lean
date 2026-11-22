module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingTheorems.T_108
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.Rings.R_196.Def
public import DartLean.Slop.Rings.R_196.P_21
public import DartLean.Slop.Rings.R_196.P_33
public import DartLean.Slop.Rings.R_196.P_42

@[expose] public section

universe u

/-! # Derived facts for `R_196` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_150). -/
theorem P_97_both_R_196 (prm : R_196.Param.{u}) : (P_97.left (R_196 prm) ∧ P_97.right (R_196 prm)) := by
  have h0 : P_21 (R_196 prm) := P_21_R_196 prm
  have t0 := T_150 (R := (R_196 prm))
  tauto

/-- Derived (std). -/
theorem P_97_left_R_196 (prm : R_196.Param.{u}) : P_97.left (R_196 prm) := by
  have h0 : (P_97.left (R_196 prm) ∧ P_97.right (R_196 prm)) := P_97_both_R_196 prm
  tauto

/-- Derived (LOG_100691). -/
theorem P_34_R_196 (prm : R_196.Param.{u}) : P_34 (R_196 prm) := by
  have h0 : P_33 (R_196 prm) := P_33_R_196 prm
  have h1 : P_97.left (R_196 prm) := P_97_left_R_196 prm
  have t0 := T_100691 (R := (R_196 prm))
  tauto

/-- Derived (LOG_108). -/
theorem P_44_R_196 (prm : R_196.Param.{u}) : P_44 (R_196 prm) := by
  have h0 : P_42 (R_196 prm) := P_42_R_196 prm
  have t0 := T_108 (R := (R_196 prm))
  tauto

end DartLean
