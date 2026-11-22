module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000561`: reduced + nil radical ⟹ semiprimitive.

`P_22` gives that every element of `J(R)` is nilpotent, and `P_10` (reduced) says the only
nilpotent element is `0`; hence `J(R) = ⊥`, which is `P_6`.  No commutativity is required. -/
@[dart_ring_theorem]
theorem T_561 : P_10 R ∧ P_22 R → P_6 R := by
  dsimp [P_10, P_22, P_6]
  rintro ⟨hred, hnil⟩
  have := hred
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact (hnil x hx).eq_zero

end DartLean
