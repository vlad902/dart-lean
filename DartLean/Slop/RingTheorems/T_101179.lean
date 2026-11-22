module

public import DartLean.Slop.FPF.AbelianTopFPFOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101179` — exchange ∧ quasi-duo (L) ∧ FPF (R) ⟹ Ore (R)

**Proof.**  An instance of `AbelianTopFPF.P_94_left`: if `R` is FPF on one side and
`R ⧸ J(R)` is an abelian exchange ring, then `R` is Ore on that side.  Quasi-duo on either side
makes `R ⧸ J(R)` reduced (a maximal one-sided ideal is two-sided, so `R ⧸ J(R)` is a subdirect
product of division rings), hence abelian; exchange passes to the factor ring `R ⧸ J(R)`.
The proof of `AbelianTopFPF.P_94_left` (orthogonal central idempotents from the exchange
property, a single functional `F` with `F(X) = 1` on a f.g. generator, `R s + R b = R d`, the
module `(R × R) ⧸ R(x, -d)` for regularity of `u` in `s = u d`, and a stable-range-one
denominator) is in `DartLean/Slop/FPF/AbelianTopFPFOre.lean`.  No source was found in DaRT's
publications or the held FPF literature (Faith–Page 1984, Page 1983, Faith 1999); the argument is
this project's own (`citation: []`).  No hypothesis beyond DaRT's is needed.

The forms with quasi-duo on the other side and with abelian (`P_40`) in place of quasi-duo are
derivable from this row in the base (for exchange rings left and right quasi-duo agree,
`T_100475`, and abelian exchange rings are quasi-duo); `AbelianTopFPF.P_94_right_of_qd` proves
both quasi-duo sides directly.
-/

variable {R : Type u} [Ring R]

/-- **T_101179**: exchange ∧ quasi-duo (L) ∧ FPF (R) ⟹ Ore (R). -/
@[dart_ring_theorem]
theorem T_101179 : P_47 R ∧ P_96.left R ∧ P_79.{u}.right R → P_94.right R :=
  fun ⟨h, h96, h79⟩ => AbelianTopFPF.P_94_right_of_qd (Or.inl h96) (Or.inl h) h79

/-- Mirror of **T_101179**. -/
theorem T_101179_left : P_47 R ∧ P_96.right R ∧ P_79.{u}.left R → P_94.left R :=
  fun ⟨h, h96, h79⟩ => AbelianTopFPF.P_94_left_of_qd (Or.inr h96) (Or.inl h) h79

end DartLean
