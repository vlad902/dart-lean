module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.RingProperties.P_3.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100420` — a simple ring is simple-injective

**Citation.**  None (no published source identified; `citation: []`).  The argument: the socle is
a two-sided ideal, so in a simple ring it is `0` (simple-injectivity is vacuous, `LOG_000575`) or
`R` (semisimple, hence self-injective).

**Statement vs. entry.**  Same as the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100420**: a simple ring is simple-injective on both sides. -/
@[dart_ring_theorem]
theorem T_100420 (h : P_3 R) : P_107.left R ∧ P_107.right R := by
  have : IsSimpleRing R := h
  have : IsSimpleRing Rᵐᵒᵖ := P_3.symmetric h
  exact ⟨SimpleInjectiveRules.P_107_left_of_isSimpleRing,
    SimpleInjectiveRules.P_107_left_of_isSimpleRing (R := Rᵐᵒᵖ)⟩

end DartLean
