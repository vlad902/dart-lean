module

public import DartLean.Slop.FPF.AbelianTopFPFOppositeOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101179` — exchange ∧ quasi-duo (L) ∧ FPF (L or R) ⟹ Ore (R)

**Proof.**  An instance of `AbelianTopFPF.P_94_left`: if `R` is FPF on one side and
`R ⧸ J(R)` is an abelian exchange ring, then `R` is Ore on that side.  Quasi-duo on either side
makes `R ⧸ J(R)` reduced (a maximal one-sided ideal is two-sided, so `R ⧸ J(R)` is a subdirect
product of division rings), hence abelian; exchange passes to the factor ring `R ⧸ J(R)`.
The proof of `AbelianTopFPF.P_94_left` (orthogonal central idempotents from the exchange
property, a single functional `F` with `F(X) = 1` on a f.g. generator, `R s + R b = R d`, the
module `(R × R) ⧸ R(x, -d)` for regularity of `u` in `s = u d`, and a stable-range-one
denominator) is in `DartLean/Slop/FPF/AbelianTopFPFOre.lean`.  No published source is known;
the argument is this project's own.

If `R` is FPF on the left instead, the quasi-duo and exchange hypotheses give a faithful graph
quotient, stable range one, and essentiality of principal left ideals, which produce a regular
right denominator (`AbelianTopFPF.P_94_both_of_left_FPF`); this yields Ore on both sides.

The forms with quasi-duo on the other side and with abelian (`P_40`) in place of quasi-duo are
derivable from this row in the base (for exchange rings left and right quasi-duo agree,
`T_100475`, and abelian exchange rings are quasi-duo); `AbelianTopFPF.P_94_right_of_qd` proves
both quasi-duo sides directly.
-/

variable {R : Type u} [Ring R]

/-- **T_101179**: exchange ∧ quasi-duo (L) ∧ FPF (L or R) ⟹ Ore (R). -/
@[dart_ring_theorem]
theorem T_101179 :
    P_47 R ∧ P_96.left R ∧ (P_79.{u}.left R ∨ P_79.{u}.right R) → P_94.right R := by
  rintro ⟨h, h96, h79 | h79⟩
  · have hab := isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo h96)
    exact (AbelianTopFPF.P_94_both_of_left_FPF
      (IsExchange.surjective h _ Ideal.Quotient.mk_surjective) hab h79).2
  · exact AbelianTopFPF.P_94_right_of_qd (Or.inl h96) (Or.inl h) h79

end DartLean
