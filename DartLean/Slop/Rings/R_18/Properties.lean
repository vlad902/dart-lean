module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Slop.Rings.R_18.Dimension
public import DartLean.RingProperties.P_55.Def
public import DartLean.RingProperties.P_60.Def

@[expose] public section

/-! # `R_18`: ring-property facts

Proofs of `P_m` facts about `R_18` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_55_R_18 : P_55 R_18 := by
  dsimp [P_55, R_18]
  refine ⟨Field.toIsField _, ?_⟩
  exact @IsAlgClosed.of_ringEquiv (AlgebraicClosure ℚ) (AlgebraicClosure.instField ℚ)
    (AlgebraicClosure ℚ) (Field.toIsField (AlgebraicClosure ℚ)).toField (RingEquiv.refl _)
    (AlgebraicClosure.isAlgClosed ℚ)

end

section

@[dart_ring_property]
theorem P_60_R_18 : P_60 R_18 := by
  dsimp [P_60, R_18]
  exact ⟨Field.toIsField _, inferInstance⟩

end

section

@[dart_ring_property]
theorem P_149_R_18 : P_149 R_18 := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_18_card_eq]

end

end DartLean
