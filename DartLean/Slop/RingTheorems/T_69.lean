module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_75.Def


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of `LOG_000069`: a left V ring is semiprimitive.

`P_75.left R` says every left `R`-module `M` has `sInf {N : Submodule R M | IsCoatom N} = ⊥`,
i.e. `Module.jacobson R M = ⊥`. Instantiating at `M := R` gives `Module.jacobson R R = ⊥`, and
`Ring.jacobson R` is by definition (`abbrev`) `Module.jacobson R R`, so this is literally
`P_6 R`. -/
theorem T_69_of_left : P_75.left R → P_6 R := by
  dsimp [P_75, P_6]
  intro h
  exact h R

/-- DART `LOG_000069`: "ring is V ring on the left or right ⟹ ring is semiprimitive".

The hypothesis is DART's side code 4 ("on the left or right"), i.e. a genuine *disjunction*
`P_75.left R ∨ P_75.right R`, not the left-and-right conjunction.

The left disjunct is `T_69_of_left`. For the right disjunct, `P_75.right R` is by definition
`P_75.left Rᵐᵒᵖ`, so `T_69_of_left` applied at `Rᵐᵒᵖ` yields `P_6 Rᵐᵒᵖ`; since `P_6`
(semiprimitive) is a `SymmetricRingProperty`, `SymmetricRingProperty.symmetric_iff` transports
that back to `P_6 R`. (This repo proves the left/right agreement of the Jacobson radical in
`DartLean.RingProperties.P_24.Def`, which is what makes `P_6.symmetric` available.)

The implication holds for arbitrary rings. -/
@[dart_ring_theorem]
theorem T_69 : (P_75.left R ∨ P_75.right R) → P_6 R := by
  rintro (h | h)
  · exact T_69_of_left h
  · exact (P_6.symmetric_iff R).mpr (T_69_of_left (R := Rᵐᵒᵖ) h)

end DartLean
