module

public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingTheorems.T_100403
public import DartLean.Slop.RingTheorems.T_100851
public import DartLean.Slop.RingTheorems.T_209
public import DartLean.Slop.Rings.R_10.Def
public import DartLean.Slop.Rings.R_10.Properties

@[expose] public section

/-! # Derived facts for `R_10` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_209). -/
theorem P_51_R_10 (prm : R_10.Param) : P_51 (R_10 prm) := by
  have h0 : P_1 (R_10 prm) := P_1_R_10 prm
  have t0 := T_209 (R := (R_10 prm))
  tauto

/-- Derived (LOG_74). -/
theorem P_104_right_R_10 (prm : R_10.Param) : P_104.right (R_10 prm) := by
  have h0 : P_76.right (R_10 prm) := P_76_right_R_10 prm
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := (R_10 prm)) (P_1_R_10 prm)
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := (R_10 prm)) (P_1_R_10 prm)
  have t0 := T_74 (R := (R_10 prm))
  tauto

/-- Derived (std). -/
theorem P_104_either_R_10 (prm : R_10.Param) : (P_104.left (R_10 prm) ∨ P_104.right (R_10 prm)) := by
  have h0 : P_104.right (R_10 prm) := P_104_right_R_10 prm
  tauto

/-- Derived (LOG_100403). -/
theorem P_155_R_10 (prm : R_10.Param) : P_155 (R_10 prm) := by
  have h0 : (P_104.left (R_10 prm) ∨ P_104.right (R_10 prm)) := P_104_either_R_10 prm
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := (R_10 prm)) (P_1_R_10 prm)
  have t0 := T_100403 (R := (R_10 prm))
  tauto

/-- Derived (LOG_100851). -/
theorem P_34_R_10 (prm : R_10.Param) : P_34 (R_10 prm) := by
  have h0 : P_51 (R_10 prm) := P_51_R_10 prm
  have h1 : P_155 (R_10 prm) := P_155_R_10 prm
  have t0 := T_100851 (R := (R_10 prm))
  tauto

end DartLean
