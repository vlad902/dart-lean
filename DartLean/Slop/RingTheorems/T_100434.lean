module

public import DartLean.Slop.Regular.ICAndACCPRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100434` — an NI ring is IC

**Citation** (`T_100434/CITE.yaml`): D. Khurana and T. Y. Lam, *Rings with internal
cancellation*, J. Algebra 284 (2005), 203–235, Proposition 5.2(1): if `I ⊆ rad R` is an ideal and
`R / I` is IC, then `R` is IC.  In an NI ring the nilpotents form an ideal `N ⊆ J(R)` and `R / N`
is reduced, hence Abelian, hence IC.

**Proof here** (`ICAndACCP.p158_of_abelian_mod`): no quotient ring is formed.  IC is
"every regular element is unit-regular" (`P158.RegUReg`); for `a = a y a`, `y = y a y` the
idempotents `e = y a`, `f = a y` agree modulo `N` (idempotent commutators `g r - r g` are
differences of square-zero elements), so `e f + (1 - e)(1 - f) ∈ 1 + N` is a unit conjugating
`f` to `e`, and `y + (1 - e) w` is a unit inner inverse of `a`.

**Generality.**  The statement is the entry as stated.  The helper proves more: any ring with a
two-sided ideal `I`, `1 + I ⊆ Rˣ`, and `R / I` Abelian is IC. -/

variable {R : Type u} [Ring R]

/-- **T_100434**: an NI ring is IC (internal cancellation). -/
@[dart_ring_theorem]
theorem T_100434 : P_33 R → P_158 R := ICAndACCP.p158_of_p33

end DartLean
