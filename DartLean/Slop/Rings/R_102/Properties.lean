module

public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.Rings.R_102.Def
public import DartLean.RingProperties.P_37.Def
public import Mathlib.Algebra.GroupWithZero.Idempotent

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

/-- **`PROP_000037` (strongly connected) for `RING_000102`**. -/
@[dart_ring_property]
theorem P_37_R_102 : P_37 R_102 :=
  fun _ he => IsIdempotentElem.iff_eq_zero_or_one.mp he

end DartLean
