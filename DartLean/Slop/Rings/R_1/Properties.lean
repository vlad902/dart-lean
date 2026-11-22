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

/-- `ℤ` is a semifir (`PROP_000015`): as a PID, every finitely generated ideal is a finitely
generated torsion-free `ℤ`-module, hence free, and `ℤ` has IBN.  (DART derives this through its
rules; this is a direct proof.) -/
@[dart_ring_property]
theorem P_15_R_1 : P_15 R_1 := by
  have h : P_15 ℤ := by
    dsimp [P_15, P_44]
    refine ⟨fun I hI => ?_, inferInstance⟩
    have : Module.Finite ℤ I := Module.Finite.iff_fg.mpr hI
    exact Module.free_of_finite_type_torsion_free'
  exact h

end

section

/-- `R_1 = ℤ` lifts idempotents modulo `J(ℤ) = 0` trivially. -/
@[dart_ring_property]
theorem P_26_R_1 : P_26 R_1 := P_26_of_jacobson_eq_bot R_1_jacobson_eq

end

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

/-- `R_1 = ℤ` is not Zorn: Zorn ⟹ I_0 (`T_130`), and `ℤ` is not I_0 (`not_P_48_R_1`). -/
@[dart_ring_property]
theorem not_P_49_R_1 : ¬ P_49 R_1 := fun h => not_P_48_R_1 (T_130.mp h).1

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

/-- `ℤ` is a Krull domain (Dedekind, `T_284`). -/
@[dart_ring_property]
theorem P_130_R_1 : P_130 R_1 := T_284 P_111_R_1

end

section

/-- `ℤ` is a Mori domain (Krull, `T_286`). -/
@[dart_ring_property]
theorem P_122_R_1 : P_122 R_1 := T_286 P_130_R_1

end

section

/-- `ℤ` is a GCD domain (a UFD, `T_321`). -/
@[dart_ring_property]
theorem P_123_R_1 : P_123 R_1 := (T_321.mp ⟨P_1_R_1, P_114_R_1⟩).2.1

end

section

/-- `ℤ` is a Schreier domain (GCD, `T_307`). -/
@[dart_ring_property]
theorem P_126_R_1 : P_126 R_1 := T_307 P_123_R_1

end

section

/-- `ℤ` is a normal domain (Dedekind, `T_298`). -/
@[dart_ring_property]
theorem P_127_R_1 : P_127 R_1 := T_298 P_111_R_1

end

section

/-- **`ℤ` is excellent** — Stacks [07QS](https://stacks.math.columbia.edu/tag/07QS), which is
DART's own cited reason.  See `DartLean/Slop/Excellence/DedekindExcellent.lean`: `ℤ` is a regular Noetherian
domain of Krull dimension `≤ 1` with `CharZero`, hence a G-ring, J-2 and universally catenary. -/
@[dart_ring_property]
theorem P_136_R_1 : P_136 R_1 := by
  dsimp [P_136, R_1]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_int, isJ2_int⟩, isUniversallyCatenaryRing_int⟩

end

section

/-- `ℤ` is N-1 (normal domain, `T_410`). -/
@[dart_ring_property]
theorem P_137_R_1 : P_137 R_1 := T_410 P_127_R_1

end

section

/-- `ℤ` is N-2: excellent (`P_136_R_1`) ⟹ quasi-excellent ⟹ Nagata ⟹ universally Japanese,
and a universally Japanese domain is N-2 (`T_357`, `T_358`, `T_348`, `T_368`). -/
@[dart_ring_property]
theorem P_138_R_1 : P_138 R_1 :=
  T_368 ⟨P_8_R_1, (T_348.mp (T_358 (T_357.mp P_136_R_1).1)).2⟩

end

section

/-- `PROP_000146` (potent) fails for `RING_000001` (`ℤ`): potent ⟹ I_0 (the first conjunct of
`P_146`; `T_377`), and `ℤ` is not I_0. -/
@[dart_ring_property]
theorem not_P_146_R_1 : ¬ P_146 R_1 := fun h => not_P_48_R_1 h.1

end

end DartLean
