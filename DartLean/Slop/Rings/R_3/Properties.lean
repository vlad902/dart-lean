module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_3.Def
public import DartLean.Slop.Rings.R_3.Dimension
public import DartLean.Slop.Fields.OrderedFieldProperties
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # `R_3`: ring-property facts

Proofs of `P_m` facts about `R_3` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℝ` is a Euclidean field: it is an ordered field and every nonnegative real is a square. -/
@[dart_ring_property]
theorem P_56_R_3 : P_56 R_3 :=
  P_56_of_isStrictOrderedRing ℝ fun x hx => ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩

end

section

@[dart_ring_property]
theorem not_P_149_R_3 : ¬ P_149 R_3 := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_3_card_eq]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

end

end DartLean
