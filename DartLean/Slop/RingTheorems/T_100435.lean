module

public import DartLean.Slop.Regular.ICAndACCPRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100435` — a right quasi-duo ring is IC

**Citation** (`T_100435/CITE.yaml`): D. Khurana and T. Y. Lam, *Rings with internal
cancellation*, J. Algebra 284 (2005), 203–235, Proposition 5.2(1) (IC lifts modulo an ideal
inside the Jacobson radical), applied to `J(R)`: for a one-sided quasi-duo ring `R / J` is
reduced, hence Abelian, hence IC.

**Proof here** (`ICAndACCP.p158_of_p96_left`): for left quasi-duo `R` every nilpotent lies in
`J(R)` (`YuQD.isNilpotent_mem_jacobson_of_P_96_left`, H.-P. Yu, *On quasi-duo rings*, Glasgow
Math. J. 37 (1995)), so `J(R)` contains the square-zero elements `g r (1 - g)`, and
`ICAndACCP.p158_of_sqZero_mod` applies with `I = J(R)`.  The right-handed statement is the left
one at `Rᵐᵒᵖ`, transported back by the left–right symmetry of IC (`P_158.symmetric`).

**Generality.**  Both sides are proved; the entry's row is the right-hand one. -/

variable {R : Type u} [Ring R]

/-- **T_100435**: a right quasi-duo ring is IC. -/
@[dart_ring_theorem]
theorem T_100435 : P_96.right R → P_158 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_158).mpr (ICAndACCP.p158_of_p96_left h)

end DartLean
