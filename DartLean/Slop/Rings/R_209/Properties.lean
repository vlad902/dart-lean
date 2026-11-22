module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_209.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # `R_209`: ring-property facts

Proofs of `P_m` facts about `R_209` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000209`: it is a subring of
the commutative ring `∏_{i∈ℕ} ℚ`. -/
@[dart_ring_property]
theorem P_1_R_209 : P_1 R_209 := by
  dsimp [P_1, R_209]
  infer_instance

end

section

/-- `PROP_000149` (countable) for `RING_000209`: an eventually constant rational sequence is a
rational constant plus a finitely supported sequence. -/
@[dart_ring_property]
theorem P_149_R_209 : P_149 R_209 := by
  have hr : Set.Countable (Set.range (fun p : ℚ × (ℕ →₀ ℚ) => fun n : ℕ => p.1 + p.2 n)) :=
    Set.countable_range _
  have hsub : (evConstSubring : Set (ℕ → ℚ)) ⊆
      Set.range (fun p : ℚ × (ℕ →₀ ℚ) => fun n : ℕ => p.1 + p.2 n) := by
    rintro g ⟨c, N, hN⟩
    refine ⟨(c, Finsupp.ofSupportFinite (fun n => g n - c) ?_), ?_⟩
    · refine (Set.finite_Iio N).subset fun n hn => ?_
      by_contra h
      exact hn (by simp [hN n (not_lt.mp h)])
    · funext n
      simp
  exact (hr.mono hsub).to_subtype

end

/-- **`PROP_000073` (nonsingular) for `RING_000209`**, on the right. -/
@[dart_ring_property]
theorem P_73_right_R_209 : P_73.right R_209 :=
  isLeftNonsingular_of_isReduced inferInstance

end DartLean
