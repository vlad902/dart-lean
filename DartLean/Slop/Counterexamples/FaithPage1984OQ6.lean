module

public import DartLean.Slop.Rings.R_100919.Properties
public import DartLean.Slop.Rings.R_118.ParamNonempty

@[expose] public section

/-! # Faith–Page 1984, Open Question 6 and the footnote on p. 1.8: the nonsingular case is false

C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture
Note Series **88**, CUP 1984, **Open Question 6** (p. 0.1): "If R is right FPF is
Q_cℓ = Q^r_max(R)? Answer is yes if R is right nonsingular (semiprime) by Chapter 3, …". The
footnote on p. 1.8 likewise states that "any right nonsingular FPF ring R has a right quotient
ring Q_cℓ(R) …". The book defines `Q_cℓ(R)` as the **classical right quotient ring**, which exists
iff the regular elements satisfy the right Ore condition (p. 1.17).

Refuted: a right nonsingular (even reduced, hence semiprime) right FPF ring need not be right
Ore, so it need not have a classical right quotient ring at all.

**Counterexample**: `R_100919 R_118.Param.cohnOp`, the sequences in `∏_ℕ D` lying in Cohn's simple
left PID `T = K[t; α, δ]` (DaRT `RING_000118`) at almost all coordinates, `D` the left classical
quotient division ring of `T`. It is reduced (`P_10_R_100919`), right nonsingular
(`P_73_right_R_100919`), semiprime (`P_11_R_100919`), right FPF (`P_79_right_R_100919`) and not right
Ore (`not_P_94_right_R_100919`). Here `P_94.right R` is Mathlib's `OreSet` on the regular elements
of `Rᵐᵒᵖ`, i.e. exactly the right Ore condition for `R`. -/

namespace DartLean

/-- **Faith–Page 1984, OQ6 / p. 1.8 (nonsingular case) is false**: a right nonsingular right FPF
ring need not be right Ore (so need not have a classical right quotient ring). -/
theorem FaithPage1984OQ6_false :
    ¬ ∀ (R : Type) [Ring R], P_73.right R → P_79.right R → P_94.right R := fun h =>
  not_P_94_right_R_100919 R_118.Param.cohnOp
    (h _ (P_73_right_R_100919 _) (P_79_right_R_100919 _))

/-- The "(semiprime)" reading of the same remark is false too. -/
theorem FaithPage1984OQ6_semiprime_false :
    ¬ ∀ (R : Type) [Ring R], P_11 R → P_79.right R → P_94.right R := fun h =>
  not_P_94_right_R_100919 R_118.Param.cohnOp (h _ (P_11_R_100919 _) (P_79_right_R_100919 _))

/-- Even a reduced right FPF ring need not be right Ore. -/
theorem FaithPage1984OQ6_reduced_false :
    ¬ ∀ (R : Type) [Ring R], P_10 R → P_79.right R → P_94.right R := fun h =>
  not_P_94_right_R_100919 R_118.Param.cohnOp (h _ (P_10_R_100919 _) (P_79_right_R_100919 _))

end DartLean
