module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Regular.StablyFinite

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Left-handed core of DART `LOG_000113`: a ring of finite **left** uniform dimension is stably
finite.

`P_85.left R` is definitionally `HasFiniteUniformDimension R R`, so this is
`StablyFinite.isStablyFiniteRing_of_hasFiniteUniformDimension` (`DartLean/Slop/Regular/StablyFinite.lean`): `Rⁿ` again
has finite uniform dimension by additivity over finite direct sums
(`hasFiniteUniformDimension_pi_fin`), a module of finite uniform dimension has a Dedekind-finite
endomorphism ring (`StablyFinite.isDedekindFiniteMonoid_moduleEnd`, Lam, *Lectures on Modules and Rings*,
§6C), and `Mₙ(R)` is Dedekind finite iff `End_R(Rⁿ)` is. -/
theorem T_113_core (h : P_85.left R) : P_42 R :=
  StablyFinite.isStablyFiniteRing_of_hasFiniteUniformDimension h

/-- DART `LOG_000113` (`variety = 0`, `active = true`):
*"ring is finite uniform dimension on the left or right `===>` ring is stably finite"*.

DART gives `PROP_000085` ("finite uniform dimension") side code `4`, i.e. the *disjunction* of
the two one-sided readings, so the hypothesis is spelled `P_85.left R ∨ P_85.right R` (cf. `T_240`).
`PROP_000042` ("stably finite") has side code `0` and is symmetric.

The right-hand case reduces to the left-hand one: `P_85.right R` is by definition
`P_85.left Rᵐᵒᵖ`, and `P_42` is a `SymmetricRingProperty`, so `T_113_core` at `Rᵐᵒᵖ` transports
back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T_113 : P_85.left R ∨ P_85.right R → P_42 R := by
  rintro (h | h)
  · exact T_113_core h
  · exact (P_42.symmetric_iff R).mpr (T_113_core (R := Rᵐᵒᵖ) h)

end DartLean
