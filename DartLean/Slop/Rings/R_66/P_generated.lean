module

public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingTheorems.T_100820
public import DartLean.Slop.Regular.SimpleArtinianRegular
public import DartLean.Slop.RingTheorems.T_206
public import DartLean.Slop.RingTheorems.T_207
public import DartLean.Slop.RingTheorems.T_32
public import DartLean.Slop.Rings.R_66.Def
public import DartLean.Slop.Rings.R_66.Properties

@[expose] public section

/-! # Derived facts for `R_66` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (std). -/
theorem not_P_67_both_R_66 : ¬ (P_67.left R_66 ∧ P_67.right R_66) := by
  have h0 : ¬ P_67.right R_66 := not_P_67_right_R_66
  tauto

/-- Derived (LOG_32). -/
theorem not_P_14_R_66 : ¬ P_14 R_66 := by
  have h0 : ¬ (P_67.left R_66 ∧ P_67.right R_66) := not_P_67_both_R_66
  have t0 := T_32 (R := R_66)
  tauto

/-- Failure of regularity excludes simple Artinianness. -/
theorem not_P_4_R_66 : ¬ P_4 R_66 :=
  fun h => not_P_14_R_66 (BaerRegularDF.of_P_4 h).2.1

/-- Derived (LOG_206). -/
theorem P_6_R_66 : P_6 R_66 := by
  have h0 : P_3 R_66 := P_3_R_66
  have t0 := T_206 (R := R_66)
  tauto

/-- Derived (LOG_207). -/
theorem not_P_30_R_66 : ¬ P_30 R_66 := by
  have h0 : ¬ P_4 R_66 := not_P_4_R_66
  have h1 : P_6 R_66 := P_6_R_66
  have t0 := T_207 (R := R_66)
  tauto

/-- Derived (LOG_206). -/
theorem P_29_R_66 : P_29 R_66 := by
  have h0 : P_3 R_66 := P_3_R_66
  have t0 := T_206 (R := R_66)
  tauto

/-- Derived (LOG_100820). -/
theorem not_P_51_R_66 : ¬ P_51 R_66 := by
  have h0 : ¬ P_30 R_66 := not_P_30_R_66
  have h1 : P_29 R_66 := P_29_R_66
  have t0 := T_100820 (R := R_66)
  tauto

end DartLean
