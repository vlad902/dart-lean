module

public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.Rings.R_102.Def

@[expose] public section

/-! # `R_102`: ring-property facts

Proofs of `P_m` facts about `R_102` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_152_R_102 : P_152 R_102 := by
  dsimp [P_152, R_102, IsIdempotentElem]
  decide

end

end DartLean
