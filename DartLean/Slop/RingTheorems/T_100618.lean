module

public import DartLean.Slop.RingTheorems.T_100618.FISemiregularUnitRegular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100618` — semiregular ∧ FI-injective on both sides ⟹ stable range 1 ∧ clean

Von Neumann regular rings are semiregular, so the result also applies to them.

**No citation.**  The argument is original to this project.  The engine
(`FISemiregular.isUnitRegular_quot`, left-handed) shows that `R̄ = R ⧸ J(R)` is unit-regular by
running the regular-ring cancellation argument in `R̄` while FI-injectivity is only used in `R`:

* idempotents of `R̄` lift into corners, countable orthogonal families lift orthogonally, and
  equivalences lift (Lam, *A First Course in Noncommutative Rings*, 2nd ed., (21.21), (21.24),
  (21.25)), so (N1) and the Mohamed–Müller iteration hold in `R̄`;
* comparability: a Zorn-maximal partial isomorphism `G` between `R c` and `R d` (`c`, `d`
  orthogonal lifts) extends by left FI to right multiplications `t`, `u`; with `s = t u - c`,
  `dom G ⊆ l(s)`, and `eq_zero_of_mul_eq_zero_of_lift` (injectivity of `·s̄` on a summand `R̄ Ū`
  lifts to injectivity of `·s` on `R U`) shows that the leftovers of `c̄`, `d̄` after the kernels
  of `·s̄`, `·s̄'` have no nonzero isomorphic cyclic submodules;
* internal cancellation then gives unit-regularity (Ehrlich's criterion; Goodearl, *Von Neumann
  Regular Rings*, Thm 4.1).

Then `R̄` has stable range 1 (`T_47`, Goodearl Prop. 4.12), which lifts to `R`, and `R̄` is clean
(`T_48`, Camillo–Khurana), which lifts to `R` because idempotents lift. -/

variable {R : Type u} [Ring R]

/-- **T_100618** (side codes `0:50 ∧ 1:108 ⟹ 0:27 ∧ 0:52`): *semiregular ∧ FI-injective (left and
right) ⟹ stable range 1 ∧ clean*. -/
@[dart_ring_theorem]
theorem T_100618 : P_50 R ∧ P_108.left R ∧ P_108.right R → P_27 R ∧ P_52 R :=
  fun ⟨h50, hL, hR⟩ => FISemiregular.p27_and_p52 h50 hL hR

end DartLean
