module

public import DartLean.RingProperties.P_113.Def
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_321
public import DartLean.Slop.RingTheorems.T_307
public import DartLean.Slop.Rings.R_1.P_generated
public import DartLean.Slop.RingTheorems.T_298
public import DartLean.Slop.RingTheorems.T_284
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.RingTheorems.T_410
public import DartLean.Slop.RingTheorems.T_357
public import DartLean.Slop.RingTheorems.T_358
public import DartLean.Slop.RingTheorems.T_348
public import DartLean.Slop.RingTheorems.T_368
public import DartLean.Slop.RingProperties.P_146.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.Radicals.JacobsonBotProperties
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.RingTheorems.T_130
public import DartLean.Slop.RingTheorems.T_271
public import DartLean.Slop.RingTheorems.T_134
public import DartLean.Slop.RingTheorems.T_476

@[expose] public section

/-! # `R_1`: ring-property facts

Proofs of `P_m` facts about `R_1` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000001` (`ℤ`) does not have stable range 1

DART's reason is "use `a = 5` and `b = 13`": `(5, 13)` is a unimodular row of `ℤ`
(`(-5)·5 + 2·13 = 1`) but `5 + 13 y ∈ {1, -1}` has no integer solution.  The predicate
`PROP_000027` is stated with the *second* coefficient normalized (`x * a + b = 1`), so the
witness is transcribed as `a = 5`, `b = 2 · 13 = 26`, `x = -5`; `5 + 26 y` is still never `±1`.
-/

/-- `PROP_000027` (stable range 1) fails for `RING_000001` (`ℤ`). -/
@[dart_ring_property]
theorem not_P_27_R_1 : ¬ P_27 R_1 := by
  have key : ∀ y : ℤ, ¬ IsUnit (5 + y * 26) := by
    intro y hy
    rw [Int.isUnit_iff] at hy
    omega
  have hx : (-5 : ℤ) * 5 + 26 = 1 := by norm_num
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_1) 5 26 (-5) hx key

end

section

/-- `PROP_000047` (exchange) fails for `RING_000001` (`ℤ`): an exchange ring without nontrivial idempotents is local (`T_380`), and `ℤ` is not local. -/
@[dart_ring_property]
theorem not_P_47_R_1 : ¬ P_47 R_1 := fun h => not_P_23_R_1 (T_380.mp ⟨h, P_37_R_1⟩)

end

section

/-- `PROP_000048` (I_0) fails for `RING_000001` (`ℤ`): an I_0 ring without nontrivial idempotents is local (`T_239`), and `ℤ` is not local. -/
@[dart_ring_property]
theorem not_P_48_R_1 : ¬ P_48 R_1 := fun h => not_P_23_R_1 (T_239 ⟨h, P_37_R_1⟩)

end

section

/-- `PROP_000050` (semiregular) fails for `RING_000001` (`ℤ`): a semiregular ring without nontrivial idempotents is local (`T_271`), and `ℤ` is not local. -/
@[dart_ring_property]
theorem not_P_50_R_1 : ¬ P_50 R_1 := fun h => not_P_23_R_1 (T_271 ⟨h, P_37_R_1⟩)

end

section

/-- `PROP_000052` (clean) fails for `RING_000001` (`ℤ`): clean ⟹ exchange (`T_134`). -/
@[dart_ring_property]
theorem not_P_52_R_1 : ¬ P_52 R_1 := fun h => not_P_47_R_1 (T_134 h)

end

section

/-- `PROP_000053` (weakly clean in Šter's sense) fails for `RING_000001` (`ℤ`): such a ring without nontrivial idempotents is local (`T_476`), and `ℤ` is not local. -/
@[dart_ring_property]
theorem not_P_53_R_1 : ¬ P_53 R_1 := fun h => not_P_23_R_1 (T_476 ⟨P_37_R_1, h⟩)

end

section

@[dart_ring_property]
theorem P_113_R_1 : P_113 R_1 := by
  dsimp only [R_1]
  exact P_113.of_euclideanDomain ℤ Int.natAbs fun _ _ h => h

end

section

/-- `PROP_000146` (potent) fails for `RING_000001` (`ℤ`): potent ⟹ I_0 (the first conjunct of
`P_146`; `T_377`), and `ℤ` is not I_0. -/
@[dart_ring_property]
theorem not_P_146_R_1 : ¬ P_146 R_1 := fun h => not_P_48_R_1 h.1

end

end DartLean
