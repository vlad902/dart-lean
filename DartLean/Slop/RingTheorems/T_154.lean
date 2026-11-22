module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000154`: "ring is simple socle on the right ===> ring is nonzero socle on the right".

Both properties are stated for the *left* socle per this repo's convention (`P_98` and `P_100`
both refer to the shared `socle` from `DartLean/Slop/Socle/Socle.lean`).  A simple module is by
definition nontrivial, so a socle that is simple as a module is in particular nonzero: via
`isSimpleModule_iff_isAtom` the socle is an atom of the ideal lattice, and atoms are `≠ ⊥`. -/
@[dart_ring_theorem]
theorem T_154 : P_98.left R → P_100.left R := by
  dsimp [P_98, P_100, Ring.socle]
  intro h
  exact (isSimpleModule_iff_isAtom.mp h).1

end DartLean
