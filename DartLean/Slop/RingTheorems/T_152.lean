module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_26.Def

import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000152`: "ring is nil radical ===> ring is lift/rad".

If the Jacobson radical `J(R)` is nil (`P_22`: every element of `Ring.jacobson R` is nilpotent),
then idempotents lift modulo `J(R)` (`P_26`).

This is the classical "idempotents lift along nil ideals" fact, and it needs only *nil* — not
nilpotent — so DART's hypothesis is exactly right, no extra hypothesis required. Mathlib has it
for an arbitrary (possibly noncommutative) ring as
`exists_isIdempotentElem_eq_of_ker_isNilpotent`, stated for a ring hom `f` whose kernel is
elementwise nilpotent; here `f = Ideal.Quotient.mk (Ring.jacobson R)`, whose kernel is
`Ring.jacobson R` (`Ideal.mk_ker`) and which is surjective, so every idempotent of the quotient is
in its range. -/
@[dart_ring_theorem]
theorem T_152 : P_22 R → P_26 R := by
  dsimp [P_22, P_26]
  intro h e' he'
  exact exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
    (fun x hx ↦ h x (by rwa [Ideal.mk_ker] at hx)) e'
    (Ideal.Quotient.mk_surjective e') he'

end DartLean
