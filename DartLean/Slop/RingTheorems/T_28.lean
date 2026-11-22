module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000028`: "ring is semiprimitive ===> ring is nilpotent radical".

`P_6 R` unfolds to `Ring.jacobson R = ⊥` and `P_21 R` to `IsNilpotent (Ring.jacobson R)`, so this
is immediate: the zero ideal is nilpotent of index 1. -/
@[dart_ring_theorem]
theorem T_28 : P_6 R → P_21 R := by
  dsimp [P_6, P_21]
  intro h
  exact ⟨1, by rw [Submodule.pow_one, h, Submodule.zero_eq_bot]⟩

end DartLean
