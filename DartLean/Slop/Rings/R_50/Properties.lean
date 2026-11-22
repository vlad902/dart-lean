module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_50.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_50.Dimension

@[expose] public section

/-! # `R_50`: ring-property facts

Proofs of `P_m` facts about `R_50` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_50 : P_1 R_50 := by
  dsimp [P_1, R_50]
  infer_instance

end

section

@[dart_ring_property]
theorem not_P_149_R_50 : ¬ P_149 R_50 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_50 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [R_50_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end

end DartLean
