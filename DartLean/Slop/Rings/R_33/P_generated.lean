module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingTheorems.T_52
public import DartLean.RingTheorems.T_65
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.RingTheorems.T_100026
public import DartLean.Slop.RingTheorems.T_100484
public import DartLean.Slop.RingTheorems.T_186
public import DartLean.Slop.RingTheorems.T_191
public import DartLean.Slop.RingTheorems.T_221
public import DartLean.Slop.RingTheorems.T_355
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_33.Properties

@[expose] public section

/-! # Derived facts for `R_33` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_52). -/
theorem P_8_R_33 : P_8 R_33 := by
  have h0 : P_68.left R_33 := P_68_left_R_33
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_33) (P_1_R_33)
  have t0 := T_52 (R := R_33)
  tauto

/-- Derived (LOG_65). -/
theorem P_10_R_33 : P_10 R_33 := by
  have h0 : P_8 R_33 := P_8_R_33
  have t0 := T_65 (R := R_33)
  tauto

/-- Derived (LOG_355). -/
theorem not_P_141_R_33 : ¬ P_141 R_33 := by
  have h0 : ¬ P_142 R_33 := not_P_142_R_33
  have h1 : P_10 R_33 := P_10_R_33
  have t0 := T_355 (R := R_33)
  tauto

/-- Derived (LOG_100484). -/
theorem not_P_66_right_R_33 : ¬ P_66.right R_33 := by
  have h0 : ¬ P_141 R_33 := not_P_141_R_33
  have h1 : P_1 R_33 := P_1_R_33
  have c66 := RingProperty.left_iff_right_of_isMulCommutative (P := P_66) (R := R_33) (P_1_R_33)
  have t0 := T_100484 (R := R_33)
  tauto

/-- Derived (LOG_52). -/
theorem P_67_right_R_33 : P_67.right R_33 := by
  have h0 : P_68.right R_33 := P_68_right_R_33
  have c67 := RingProperty.left_iff_right_of_isMulCommutative (P := P_67) (R := R_33) (P_1_R_33)
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_33) (P_1_R_33)
  have t0 := T_52 (R := R_33)
  tauto

/-- Derived (LOG_221). -/
theorem not_P_88_right_R_33 : ¬ P_88.right R_33 := by
  have h0 : ¬ P_66.right R_33 := not_P_66_right_R_33
  have h1 : P_67.right R_33 := P_67_right_R_33
  have c66 := RingProperty.left_iff_right_of_isMulCommutative (P := P_66) (R := R_33) (P_1_R_33)
  have c67 := RingProperty.left_iff_right_of_isMulCommutative (P := P_67) (R := R_33) (P_1_R_33)
  have c88 := RingProperty.left_iff_right_of_isMulCommutative (P := P_88) (R := R_33) (P_1_R_33)
  have t0 := T_221 (R := R_33)
  tauto

/-- Derived (LOG_100026). -/
theorem not_P_93_right_R_33 : ¬ P_93.right R_33 := by
  have h0 : ¬ P_88.right R_33 := not_P_88_right_R_33
  have c88 := RingProperty.left_iff_right_of_isMulCommutative (P := P_88) (R := R_33) (P_1_R_33)
  have c93 := RingProperty.left_iff_right_of_isMulCommutative (P := P_93) (R := R_33) (P_1_R_33)
  have t0 := T_100026 (R := R_33)
  tauto

/-- Derived (std). -/
theorem not_P_93_left_R_33 : ¬ P_93.left R_33 := by
  have h0 : P_1 R_33 := P_1_R_33
  have h1 : ¬ P_93.right R_33 := not_P_93_right_R_33
  have c93 := fun hc : P_1 R_33 => RingProperty.left_iff_right_of_isMulCommutative (P := P_93) (R := R_33) hc
  tauto

/-- Derived (LOG_186). -/
theorem P_15_R_33 : P_15 R_33 := by
  have h0 : P_68.left R_33 := P_68_left_R_33
  have c68 := RingProperty.left_iff_right_of_isMulCommutative (P := P_68) (R := R_33) (P_1_R_33)
  have t0 := T_186 (R := R_33)
  tauto

/-- Derived (LOG_191). -/
theorem not_P_64_left_R_33 : ¬ P_64.left R_33 := by
  have h0 : ¬ P_93.left R_33 := not_P_93_left_R_33
  have h1 : P_15 R_33 := P_15_R_33
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_33) (P_1_R_33)
  have c93 := RingProperty.left_iff_right_of_isMulCommutative (P := P_93) (R := R_33) (P_1_R_33)
  have t0 := T_191 (R := R_33)
  tauto

end DartLean
