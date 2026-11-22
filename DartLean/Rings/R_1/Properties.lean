module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Rings.R_1.Def

@[expose] public section

/-! # `R_1`: ring-property facts

Proofs of `P_m` facts about `R_1` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_1 : P_1 R_1 := by
  dsimp [P_1, R_1]
  infer_instance

end

end DartLean
