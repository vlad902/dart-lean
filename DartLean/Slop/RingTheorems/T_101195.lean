module

public import DartLean.Slop.FPF.AbelianTopFPFOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101195` — top regular ∧ quasi-duo (R) ⟹ quasi-duo (L)

**Proof.**  One-sided quasi-duo makes `R ⧸ J(R)` reduced (a maximal one-sided ideal is two-sided,
so `R ⧸ J(R)` is a subdirect product of division rings), hence abelian.  A von Neumann regular
abelian ring is an exchange ring, and for `R ⧸ J(R)` exchange, right quasi-duo, left quasi-duo and
`R ⧸ J(R)` abelian are equivalent (`T_100475_quotient`).  Lean:
`AbelianTopFPF.P_96_left_of_P_31_of_P_96_right` and its mirror.

**Citation.**  T. Y. Lam, A. S. Dugas, *Quasi-duo rings and stable range descent*, J. Pure Appl.
Algebra 195 (2005), Corollary 4.7 ((1) ⟺ (2) when `R ⧸ rad R` is π-regular, in particular von
Neumann regular), a special case of Theorem 4.6 (`R ⧸ rad R` exchange).
-/

variable {R : Type u} [Ring R]

/-- **T_101195**: top regular ∧ quasi-duo (R) ⟹ quasi-duo (L). -/
@[dart_ring_theorem]
theorem T_101195 : P_31 R ∧ P_96.right R → P_96.left R :=
  fun ⟨h31, h96⟩ => AbelianTopFPF.P_96_left_of_P_31_of_P_96_right h31 h96

/-- Mirror of **T_101195**. -/
theorem T_101195_right : P_31 R ∧ P_96.left R → P_96.right R :=
  fun ⟨h31, h96⟩ => AbelianTopFPF.P_96_right_of_P_31_of_P_96_left h31 h96

end DartLean
