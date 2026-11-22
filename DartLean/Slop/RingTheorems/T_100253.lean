module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible

@[expose] public section

universe u

namespace DartLean

/-! # `T_100253` — a Noetherian prime FPF ring is hereditary on both sides

**Citation** (`T_100253/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Theorem 4.15 (4.15.1 ⟹ 4.15.2) with Theorems 4.6/4.10: a Noetherian prime FPF ring is a bounded
Dedekind prime ring, hence hereditary on both sides.

**Statement vs. source: FPF on BOTH sides.**  Faith–Page state 4.15 for a "right (left) FPF"
ring, i.e. one-sided FPF, and the entry originally assumed right FPF only.  That one-sided
statement was attempted and **not** proved; the theorem here assumes FPF on both sides
(`FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime`).  See `docs/errata.md`.

*The attempted one-sided strengthening and why it failed.*  Everything in the one-sided argument
is formalized except one step: in a Noetherian prime **right** FPF ring, every nonzero two-sided
ideal `I` generates `R-Mod` (left trace `I I' = R`, `I' = {q ∈ Q | I q ⊆ R}`, `Q` the Goldie
quotient ring).  With that step, every nonzero ideal is invertible
(`FPFNoetherianPrime.isInvertibleIn_of_leftGenerator`), Lenagan's theorem makes `R` right
hereditary (`DartLean/Slop/ChainConditions/InvertibleIdealLenagan.lean`) and Auslander's theorem left hereditary
(`FPFNoetherianPrime.hereditary_of_rightFPF_of_leftGenerator`); left boundedness of `R` would
also suffice (`hereditary_of_rightFPF_of_leftBounded`).  Faith–Page's printed proof of the step
(4.4–4.6) is wrong-sided: 4.4 (right FPF, `R ⊆ S ⊆ Q`, `dS ⊆ R` ⟹ `S = R`) is correct, but
`End(I_R) = O_l(I)` only satisfies `O_l(I) d ⊆ R`.  Getting `d O_l(I) ⊆ R` amounts to left
boundedness, which 4.6 obtains only at the end ("by 4.2", Lenagan's 4.2B) once invertibility is
known, so it cannot supply the step.  T. G. Faticoni, *FPF rings I: The Noetherian
case*, Comm. Algebra 13 (1985) 2119–2136, assumes FPF on both sides (Thm 1.6, Cor 1.7, Thm 2.4;
its one-sided Cor 2.2 only gives right essential boundedness), and neither S. S. Page, *FPF rings
and some conjectures of C. Faith*, Canad. Math. Bull. 26 (1983), nor *Semiperfect FPF rings*,
Proc. AMS 89 (1983), nor Faticoni, Pacific J. Math. 134 (1988), treats the case.  On paper the step
reduces to: every nonzero maximal ideal `M` has `M' ≠ R`.  A proof would make every Noetherian
prime right FPF ring left bounded; a counterexample would be a Noetherian prime ring bounded on
the right but not on the left.  Compare K. R. Goodearl and R. B. Warfield, *An Introduction to
Noncommutative Noetherian Rings*, 2nd ed. (2004), p. 156: "there are no known examples of
noetherian rings which are fully bounded on one side but not on the other". -/

variable {R : Type u} [Ring R]

/-- **T_100253**: *FPF (both sides) ∧ Noetherian (both sides) ∧ prime ⟹ hereditary (both sides).* -/
@[dart_ring_theorem]
theorem T_100253 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ P_64.left R ∧ P_64.right R ∧ P_9 R →
      P_70.left R ∧ P_70.right R := by
  rintro ⟨⟨hl, hr⟩, hNl, hNr, hprime⟩
  exact FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime hl hr hNl hNr hprime

end DartLean
