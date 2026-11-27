module

public import DartLean.Slop.FPF.AbelianTopFPFOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101175` — quasi-duo (L or R) ∧ top regular ∧ FPF (R) ⟹ Ore (R)

"ring is quasi-duo on the left or right AND ring is top regular AND ring is finitely
pseudo-Frobenius on the right ===> ring is Ore ring on the right"

**Proof.**  An instance of `AbelianTopFPF.P_94_left`: if `R` is FPF on one side and
`R ⧸ J(R)` is an abelian exchange ring, then `R` is Ore on that side.  Quasi-duo on either side
(so both halves of the rule) makes `R ⧸ J(R)` reduced (a maximal one-sided ideal is two-sided,
so `R ⧸ J(R)` is a subdirect product of division rings), hence abelian; a von Neumann regular
abelian ring is exchange.
The proof of `AbelianTopFPF.P_94_left` (orthogonal central idempotents from the exchange property,
a single functional `F` with `F(X) = 1` on a f.g. generator, `R s + R b = R d`, the module
`(R × R) ⧸ R(x, -d)` for regularity of `u` in `s = u d`, and a stable-range-one denominator) is
in `DartLean/Slop/FPF/AbelianTopFPFOre.lean`.  No source was found in DaRT's publications or the
held FPF literature (Faith–Page 1984, Page 1983, Faith 1999); the argument is this project's own
(`citation: []`).  No hypothesis
beyond DaRT's is needed.
-/

variable {R : Type u} [Ring R]

/-- **T_101175**: quasi-duo (L or R) ∧ top regular ∧ FPF (R) ⟹ Ore (R). -/
@[dart_ring_theorem]
theorem T_101175 : (P_96.left R ∨ P_96.right R) ∧ P_31 R ∧ P_79.{u}.right R → P_94.right R :=
  fun ⟨h96, h, h79⟩ => AbelianTopFPF.P_94_right_of_qd h96 (Or.inr h) h79

/-- Mirror of **T_101175**. -/
theorem T_101175_left : (P_96.left R ∨ P_96.right R) ∧ P_31 R ∧ P_79.{u}.left R → P_94.left R :=
  fun ⟨h96, h, h79⟩ => AbelianTopFPF.P_94_left_of_qd h96 (Or.inr h) h79

end DartLean
