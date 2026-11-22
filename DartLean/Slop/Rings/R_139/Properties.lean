module

public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Rings.R_139.Def

@[expose] public section

/-! # `R_139`: ring-property facts

Proofs of `P_m` facts about `R_139` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℤ[X]/(X², 8)` has 64 elements. -/
@[dart_ring_property]
theorem P_43_R_139 : P_43 R_139 := Finite.of_fintype R_139

end

end DartLean
