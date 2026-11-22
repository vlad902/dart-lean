module

public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000542`: *"ring is ?-ring `===>` ring is arithmetical."*

Both properties carry DART side code `0` and are `SymmetricRingProperty`s built with
`ofCommRingProperty`, so no sidedness is involved.

This is immediate from the way `P_175` is set up: DART's definition of a "?-ring" lists
"`R` is arithmetical" as its first clause, and `P_175`'s predicate states that clause literally
as `P_159 R` (rather than re-inlining the distributive-ideal-lattice condition), so the rule is a
projection out of the conjunction — including the commutativity witness, which is shared. -/
@[dart_ring_theorem]
theorem T_542 : P_175 R → P_159 R := by
  dsimp [P_175]
  rintro ⟨_, harith, _, _⟩
  exact harith

end DartLean
