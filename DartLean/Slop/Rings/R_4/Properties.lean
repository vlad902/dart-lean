module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Slop.Rings.R_4.Dimension
public import DartLean.RingProperties.P_55.Def
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import DartLean.RingProperties.P_60.Def

@[expose] public section

/-! # `R_4`: ring-property facts

Proofs of `P_m` facts about `R_4` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℂ` is algebraically closed — the fundamental theorem of algebra (DART's own reason). -/
@[dart_ring_property]
theorem P_55_R_4 : P_55 R_4 := by
  dsimp [P_55, R_4]
  have hF := Field.toIsField ℂ
  refine ⟨hF, ?_⟩
  exact @IsAlgClosed.of_ringEquiv ℂ _ ℂ hF.toField (RingEquiv.refl ℂ) Complex.isAlgClosed

end

section

@[dart_ring_property]
theorem P_60_R_4 : P_60 R_4 := by
  dsimp [P_60, R_4]
  exact ⟨Field.toIsField ℂ, inferInstance⟩

end

section

@[dart_ring_property]
theorem not_P_149_R_4 : ¬ P_149 R_4 := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_4_card_eq]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

end

end DartLean
