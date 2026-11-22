module

public import DartLean.RingProperties.P_112.Def
public import DartLean.RingProperties.P_140.Def
public import DartLean.RingProperties.P_160.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingTheorems.T_500
public import DartLean.RingTheorems.T_523
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingTheorems.T_100113
public import DartLean.Slop.RingTheorems.T_100232
public import DartLean.Slop.RingTheorems.T_100264
public import DartLean.Slop.RingTheorems.T_100327
public import DartLean.Slop.RingTheorems.T_100364
public import DartLean.Slop.RingTheorems.T_100435
public import DartLean.Slop.RingTheorems.T_100446
public import DartLean.Slop.RingTheorems.T_100494
public import DartLean.Slop.RingTheorems.T_100495
public import DartLean.Slop.RingTheorems.T_100496
public import DartLean.Slop.RingTheorems.T_101076
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.RingTheorems.T_203
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_334
public import DartLean.Slop.RingTheorems.T_348
public import DartLean.Slop.RingTheorems.T_357
public import DartLean.Slop.RingTheorems.T_358
public import DartLean.Slop.RingTheorems.T_359
public import DartLean.Slop.RingTheorems.T_408
public import DartLean.Slop.RingTheorems.T_472
public import DartLean.Slop.RingTheorems.T_491
public import DartLean.Slop.RingTheorems.T_492
public import DartLean.Slop.RingTheorems.T_495
public import DartLean.Slop.RingTheorems.T_524
public import DartLean.Slop.RingTheorems.T_609
public import DartLean.Slop.RingTheorems.T_615
public import DartLean.Slop.RingTheorems.T_74
public import DartLean.Slop.RingTheorems.T_92
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_84.Properties

@[expose] public section

/-! # Derived facts for `R_84` — AUTO-GENERATED, do not edit by hand.

Each theorem chains tagged ring theorems over facts already proved in Lean.  Every fact here is
redundant in the rule-base closure; it exists only so downstream proofs can cite it, and is
untagged (no `@[dart_ring_property]`) so it isn't counted as a direct fact.  Regenerate rather
than edit. -/

namespace DartLean

/-- Derived (LOG_495). -/
theorem P_160_R_84 : P_160 R_84 := by
  have h0 : P_161 R_84 := P_161_R_84
  have t0 := T_495 (R := R_84)
  tauto

/-- Derived (LOG_523). -/
theorem P_172_R_84 : P_172 R_84 := by
  have h0 : P_160 R_84 := P_160_R_84
  have t0 := T_523 (R := R_84)
  tauto

/-- Derived (LOG_524). -/
theorem P_173_R_84 : P_173 R_84 := by
  have h0 : P_172 R_84 := P_172_R_84
  have t0 := T_524 (R := R_84)
  tauto

/-- Derived (LOG_334). -/
theorem P_1_R_84 : P_1 R_84 := by
  have h0 : P_173 R_84 := P_173_R_84
  have t0 := T_334 (R := R_84)
  tauto

/-- Derived (LOG_524). -/
theorem P_8_R_84 : P_8 R_84 := by
  have h0 : P_172 R_84 := P_172_R_84
  have t0 := T_524 (R := R_84)
  tauto

/-- Derived (LOG_528). -/
theorem P_76_both_R_84 : (P_76.left R_84 ∧ P_76.right R_84) := by
  have h0 : P_173 R_84 := P_173_R_84
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_84) (P_1_R_84)
  have t0 := T_528 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_76_right_R_84 : P_76.right R_84 := by
  have h0 : (P_76.left R_84 ∧ P_76.right R_84) := P_76_both_R_84
  grind

/-- Derived (LOG_74). -/
theorem P_104_right_R_84 : P_104.right R_84 := by
  have h0 : P_76.right R_84 := P_76_right_R_84
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_84) (P_1_R_84)
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := R_84) (P_1_R_84)
  have t0 := T_74 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_104_either_R_84 : (P_104.left R_84 ∨ P_104.right R_84) := by
  have h0 : P_104.right R_84 := P_104_right_R_84
  tauto

/-- Derived (LOG_492). -/
theorem P_159_R_84 : P_159 R_84 := by
  have h0 : P_1 R_84 := P_1_R_84
  have h1 : (P_104.left R_84 ∨ P_104.right R_84) := P_104_either_R_84
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := R_84) (P_1_R_84)
  have t0 := T_492 (R := R_84)
  tauto

/-- Derived (LOG_491). -/
theorem P_112_R_84 : P_112 R_84 := by
  have h0 : P_8 R_84 := P_8_R_84
  have h1 : P_159 R_84 := P_159_R_84
  have t0 := T_491 (R := R_84)
  tauto

/-- Derived (LOG_408). -/
theorem P_71_either_R_84 : (P_71.left R_84 ∨ P_71.right R_84) := by
  have h0 : P_112 R_84 := P_112_R_84
  have h1 : P_1 R_84 := P_1_R_84
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) (P_1_R_84)
  have t0 := T_408 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_71_right_R_84 : P_71.right R_84 := by
  have h0 : P_1 R_84 := P_1_R_84
  have h1 : (P_71.left R_84 ∨ P_71.right R_84) := P_71_either_R_84
  have c71 := fun hc : P_1 R_84 => RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) hc
  tauto

/-- Derived (LOG_71). -/
theorem P_23_R_84 : P_23 R_84 := by
  have h0 : P_76.right R_84 := P_76_right_R_84
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_84) (P_1_R_84)
  have t0 := T_71 (R := R_84)
  tauto

/-- Derived (LOG_100446). -/
theorem P_15_R_84 : P_15 R_84 := by
  have h0 : P_71.right R_84 := P_71_right_R_84
  have h1 : P_23 R_84 := P_23_R_84
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) (P_1_R_84)
  have t0 := T_100446 (R := R_84)
  tauto

/-- Derived (LOG_141). -/
theorem P_71_both_R_84 : (P_71.left R_84 ∧ P_71.right R_84) := by
  have h0 : P_15 R_84 := P_15_R_84
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) (P_1_R_84)
  have t0 := T_141 (R := R_84)
  tauto

/-- Derived (LOG_100113). -/
theorem P_79_both_R_84 : (P_79.left R_84 ∧ P_79.right R_84) := by
  have h0 : (P_71.left R_84 ∧ P_71.right R_84) := P_71_both_R_84
  have h1 : P_1 R_84 := P_1_R_84
  have h2 : P_8 R_84 := P_8_R_84
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) (P_1_R_84)
  have c79 := RingProperty.left_iff_right_of_isMulCommutative (P := P_79) (R := R_84) (P_1_R_84)
  have t0 := T_100113 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_79_right_R_84 : P_79.right R_84 := by
  have h0 : (P_79.left R_84 ∧ P_79.right R_84) := P_79_both_R_84
  tauto

/-- Derived (LOG_71). -/
theorem P_77_right_R_84 : P_77.right R_84 := by
  have h0 : P_76.right R_84 := P_76_right_R_84
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_84) (P_1_R_84)
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_84) (P_1_R_84)
  have t0 := T_71 (R := R_84)
  tauto

/-- Derived (LOG_615). -/
theorem P_73_right_R_84 : P_73.right R_84 := by
  have h0 : P_77.right R_84 := P_77_right_R_84
  have h1 : P_71.right R_84 := P_71_right_R_84
  have c71 := RingProperty.left_iff_right_of_isMulCommutative (P := P_71) (R := R_84) (P_1_R_84)
  have c73 := RingProperty.left_iff_right_of_isMulCommutative (P := P_73) (R := R_84) (P_1_R_84)
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_84) (P_1_R_84)
  have t0 := T_615 (R := R_84)
  tauto

/-- Derived (LOG_609). -/
theorem P_11_R_84 : P_11 R_84 := by
  have h0 : P_79.right R_84 := P_79_right_R_84
  have h1 : P_73.right R_84 := P_73_right_R_84
  have c73 := RingProperty.left_iff_right_of_isMulCommutative (P := P_73) (R := R_84) (P_1_R_84)
  have c79 := RingProperty.left_iff_right_of_isMulCommutative (P := P_79) (R := R_84) (P_1_R_84)
  have t0 := T_609 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_76_left_R_84 : P_76.left R_84 := by
  have h0 : (P_76.left R_84 ∧ P_76.right R_84) := P_76_both_R_84
  grind

/-- Derived (LOG_74). -/
theorem P_104_left_R_84 : P_104.left R_84 := by
  have h0 : P_76.left R_84 := P_76_left_R_84
  have c76 := RingProperty.left_iff_right_of_isMulCommutative (P := P_76) (R := R_84) (P_1_R_84)
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := R_84) (P_1_R_84)
  have t0 := T_74 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_104_both_R_84 : (P_104.left R_84 ∧ P_104.right R_84) := by
  have h0 : P_104.left R_84 := P_104_left_R_84
  have h1 : P_104.right R_84 := P_104_right_R_84
  tauto

/-- Derived (LOG_500). -/
theorem P_65_both_R_84 : (P_65.left R_84 ∧ P_65.right R_84) := by
  have h0 : P_160 R_84 := P_160_R_84
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_84) (P_1_R_84)
  have t0 := T_500 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_77_either_R_84 : (P_77.left R_84 ∨ P_77.right R_84) := by
  have h0 : P_77.right R_84 := P_77_right_R_84
  tauto

/-- Derived (LOG_75). -/
theorem P_25_R_84 : P_25 R_84 := by
  have h0 : (P_77.left R_84 ∨ P_77.right R_84) := P_77_either_R_84
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_84) (P_1_R_84)
  have t0 := T_75 (R := R_84)
  tauto

/-- Derived (LOG_103). -/
theorem P_24_R_84 : P_24 R_84 := by
  have h0 : P_25 R_84 := P_25_R_84
  have t0 := T_103 (R := R_84)
  tauto

/-- Derived (LOG_100327/LOG_2). -/
theorem P_145_R_84 : P_145 R_84 := by
  have h0 : P_1 R_84 := P_1_R_84
  have h1 : (P_65.left R_84 ∧ P_65.right R_84) := P_65_both_R_84
  have h2 : P_24 R_84 := P_24_R_84
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_84) (P_1_R_84)
  have t0 := T_100327 (R := R_84)
  have t1 := T_100327_2 (R := R_84)
  tauto

/-- Derived (LOG_100327/LOG_2). -/
theorem P_130_R_84 : P_130 R_84 := by
  have h0 : P_1 R_84 := P_1_R_84
  have h1 : (P_65.left R_84 ∧ P_65.right R_84) := P_65_both_R_84
  have h2 : P_24 R_84 := P_24_R_84
  have c65 := RingProperty.left_iff_right_of_isMulCommutative (P := P_65) (R := R_84) (P_1_R_84)
  have t0 := T_100327 (R := R_84)
  have t1 := T_100327_2 (R := R_84)
  tauto

/-- Derived (LOG_286). -/
theorem P_122_R_84 : P_122 R_84 := by
  have h0 : P_130 R_84 := P_130_R_84
  have t0 := T_286 (R := R_84)
  tauto

/-- Derived (LOG_101076). -/
theorem P_176_both_R_84 : (P_176.left R_84 ∧ P_176.right R_84) := by
  have h0 : P_145 R_84 := P_145_R_84
  have h1 : P_122 R_84 := P_122_R_84
  have c176 := RingProperty.left_iff_right_of_isMulCommutative (P := P_176) (R := R_84) (P_1_R_84)
  have t0 := T_101076 (R := R_84)
  tauto

/-- Derived (std). -/
theorem P_176_right_R_84 : P_176.right R_84 := by
  have h0 : (P_176.left R_84 ∧ P_176.right R_84) := P_176_both_R_84
  tauto

/-- Derived (LOG_100364). -/
theorem P_64_right_R_84 : P_64.right R_84 := by
  have h0 : P_77.right R_84 := P_77_right_R_84
  have h1 : P_176.right R_84 := P_176_right_R_84
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_84) (P_1_R_84)
  have c77 := RingProperty.left_iff_right_of_isMulCommutative (P := P_77) (R := R_84) (P_1_R_84)
  have c176 := RingProperty.left_iff_right_of_isMulCommutative (P := P_176) (R := R_84) (P_1_R_84)
  have t0 := T_100364 (R := R_84)
  tauto

/-- Derived (LOG_100264). -/
theorem P_64_both_R_84 : (P_64.left R_84 ∧ P_64.right R_84) := by
  have h0 : P_11 R_84 := P_11_R_84
  have h1 : (P_104.left R_84 ∧ P_104.right R_84) := P_104_both_R_84
  have h2 : P_64.right R_84 := P_64_right_R_84
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_84) (P_1_R_84)
  have c104 := RingProperty.left_iff_right_of_isMulCommutative (P := P_104) (R := R_84) (P_1_R_84)
  have t0 := T_100264 (R := R_84)
  tauto

/-- Derived (LOG_359). -/
theorem P_136_R_84 : P_136 R_84 := by
  have h0 : (P_64.left R_84 ∧ P_64.right R_84) := P_64_both_R_84
  have h1 : P_143 R_84 := P_143_R_84
  have c64 := RingProperty.left_iff_right_of_isMulCommutative (P := P_64) (R := R_84) (P_1_R_84)
  have t0 := T_359 (R := R_84)
  tauto

/-- Derived (LOG_357). -/
theorem P_135_R_84 : P_135 R_84 := by
  have h0 : P_136 R_84 := P_136_R_84
  have t0 := T_357 (R := R_84)
  tauto

/-- Derived (LOG_358). -/
theorem P_140_R_84 : P_140 R_84 := by
  have h0 : P_135 R_84 := P_135_R_84
  have t0 := T_358 (R := R_84)
  tauto

/-- Derived (LOG_348). -/
theorem P_139_R_84 : P_139 R_84 := by
  have h0 : P_140 R_84 := P_140_R_84
  have t0 := T_348 (R := R_84)
  tauto

end DartLean
