module

public import DartLean.Slop.Injectivity.FICentralQuotientUGP
public import DartLean.Slop.RingTheorems.T_100475

@[expose] public section

namespace DartLean

/-! # Left FI-injective quasi-duo rings have right UGP

Quasi-duo on either side makes the radical quotient reduced by Yu's Corollary 2.4 (or its
opposite-ring form). Its idempotents are central, so the cyclic FI projections yield a unit multiplier between any two
generators of the same right ideal. No published source for the
implication to UGP is known; it uses the direct proof here.
-/

universe u

variable {R : Type u} [Ring R]

/-- Left FI-injectivity and quasi-duo on the left or on the right imply the right unique generator
property. -/
@[dart_ring_theorem]
theorem T_101506 : P_108.left R ∧ (P_96.left R ∨ P_96.right R) → P_157.right R :=
  fun ⟨hfi, hqd⟩ => FICentralQuotientUGP.p157_right_of_abelian_quotient hfi
    (isAbelianRing_of_sq_eq_zero (hqd.elim sq_eq_zero_of_quasiDuo
      ExchangeQD.sq_eq_zero_of_P_96_right))

end DartLean
