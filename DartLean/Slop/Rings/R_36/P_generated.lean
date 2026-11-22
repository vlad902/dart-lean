module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_100484
public import DartLean.Slop.RingTheorems.T_13
public import DartLean.Slop.RingTheorems.T_600
public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Slop.Rings.R_36.Properties
public import DartLean.Slop.Rings.R_36.P_141

@[expose] public section

/-! # Derived facts for `R_36` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_100484). -/
theorem not_P_66_right_R_36 : ¬ P_66.right R_36 := by
  have h0 : ¬ P_141 R_36 := not_P_141_R_36
  have h1 : P_1 R_36 := P_1_R_36
  have c66 := RingProperty.left_iff_right_of_isMulCommutative (P := P_66) (R := R_36) (P_1_R_36)
  have t0 := T_100484 (R := R_36)
  tauto

/-- Derived (LOG_50). -/
theorem not_P_65_right_R_36 : ¬ P_65.right R_36 := by
  have h0 : ¬ P_66.right R_36 := not_P_66_right_R_36
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_36) (P_1_R_36)
  have c66 := RingProperty.left_iff_right_of_isMulCommutative (P := P_66) (R := R_36) (P_1_R_36)
  have t0 := T_50 (R := R_36)
  tauto

/-- Derived (std). -/
theorem not_P_65_left_R_36 : ¬ P_65.left R_36 := by
  have h0 : P_1 R_36 := P_1_R_36
  have h1 : ¬ P_65.right R_36 := not_P_65_right_R_36
  have c65 := fun hc : P_1 R_36 => RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_36) hc
  tauto

/-- Derived (LOG_600). -/
theorem not_P_88_left_R_36 : ¬ P_88.left R_36 := by
  have h0 : ¬ P_65.left R_36 := not_P_65_left_R_36
  have h1 : P_68.left R_36 := P_68_left_R_36
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_36) (P_1_R_36)
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_36) (P_1_R_36)
  have c88 := RingProperty.left_iff_right_of_isMulCommutative (P := P_88) (R := R_36) (P_1_R_36)
  have t0 := T_600 (R := R_36)
  tauto

/-- Derived (LOG_13). -/
theorem not_P_64_left_R_36 : ¬ P_64.left R_36 := by
  have h0 : ¬ P_88.left R_36 := not_P_88_left_R_36
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_36) (P_1_R_36)
  have c88 := RingProperty.left_iff_right_of_isMulCommutative (P := P_88) (R := R_36) (P_1_R_36)
  have t0 := T_13 (R := R_36)
  tauto

end DartLean
