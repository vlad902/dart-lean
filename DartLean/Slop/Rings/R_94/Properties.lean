module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_94.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

/-! # `R_94`: ring-property facts

Proofs of `P_m` facts about `R_94` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_94 : P_1 R_94 := by
  dsimp [P_1]
  infer_instance

end

section

/-- `RING_000094` is local: `R = ℚ ⊕ 𝔪` with `𝔪` the (nil) augmentation ideal. -/
@[dart_ring_property]
theorem P_23_R_94 : P_23 R_94 := by
  dsimp [P_23]
  infer_instance

end

end DartLean
