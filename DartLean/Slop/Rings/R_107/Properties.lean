module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_107.Def
public import DartLean.Slop.Rings.R_107.Dimension
public import DartLean.Slop.Fields.OrderedFieldProperties
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # `R_107`: ring-property facts

Proofs of `P_m` facts about `R_107` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Filter


/-- In an ultrapower `ℝ^ℕ/U` every nonnegative element is a square: represent it by a sequence
that is `U`-eventually nonnegative and take the pointwise real square root. -/
theorem ultrapowerReal_exists_mul_self (U : Ultrafilter ℕ) {x : Germ (U : Filter ℕ) ℝ}
    (hx : 0 ≤ x) : ∃ y : Germ (U : Filter ℕ) ℝ, x = y * y := by
  induction x using Filter.Germ.inductionOn with
  | h f =>
  have hf : ∀ᶠ n in (U : Filter ℕ), (0 : ℝ) ≤ f n := Filter.Germ.coe_le.mp hx
  exact ⟨((fun n => Real.sqrt (f n) : ℕ → ℝ) : Germ (U : Filter ℕ) ℝ),
    Filter.Germ.coe_eq.mpr (hf.mono fun n hn => (Real.mul_self_sqrt hn).symm)⟩

/-- The hyperreals form a Euclidean field (DART: "it is true for the reals, and the transfer
principle applies").  No transfer machinery is needed: a nonnegative hyperreal is represented by
an eventually-nonnegative sequence, and the pointwise real square root is a square root of it
(`ultrapowerReal_exists_mul_self`). -/
@[dart_ring_property]
theorem P_56_R_107 (prm : R_107.Param) : P_56 (R_107 prm) :=
  P_56_of_isStrictOrderedRing (Filter.Germ (prm.U : Filter ℕ) ℝ) fun _ hx =>
    ultrapowerReal_exists_mul_self prm.U hx

end

section

@[dart_ring_property]
theorem not_P_149_R_107 (prm : R_107.Param) : ¬ P_149 (R_107 prm) := by
  dsimp [P_149]
  intro h
  have := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_107_card_eq prm] at this
  exact absurd this (not_le.mpr Cardinal.aleph0_lt_continuum)

end

end DartLean
