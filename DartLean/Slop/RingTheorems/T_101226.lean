module

public import DartLean.Slop.FPF.LeftPIRFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101226` — left principal ideal ring ∧ right distributive ⟹ left FPF

**Proof** (`LeftPIRFPF.fpf_of_P_104_right`, which gives FPF on both sides; `T_101227` is the right
half).  A right distributive left Noetherian ring is right duo and right Noetherian (`T_101077`),
hence right coherent, so (Johnson's decomposition, `LeftPIRCoherent.exists_decomposition`) `R` is a
finite product of prime left PIRs and rings Artinian on both sides; every factor is again a left
PIR and right distributive, and FPF passes to finite products.  On a factor, right distributivity
also gives a right PIR (`T_100829`).
* **Artinian factor**: a two-sided PIR that is left Artinian is quasi-Frobenius (`T_100200`), and
  QF rings are FPF on both sides (`T_256`).
* **Prime factor**: right duo makes it a domain.  It is then left duo too
  (`LeftPIRFPF.leftDuo_of_rightDuo`): `bR` is a two-sided ideal, so `bR = R(be)` with `b = d b e`;
  right duo turns this into `b = b d' e`, so `e` is a unit and `bR ⊆ Rb`.  A domain that is duo
  and Ore on both sides and Bezout on both sides is FPF on both sides (`T_100774` and its mirror,
  Faith–Page 4.7).

This avoids Tuganbaev's structure theorem (*Semidistributive Modules and Rings*, Kluwer 1998,
Thm 9.18(2)).
-/

variable {R : Type u} [Ring R]

/-- **T_101226** (matching `T_101226/LOG.yaml`, side codes `2:66 ∧ 3:104 ⟹ 2:79`): *a left
principal ideal ring that is right distributive is left FPF.* -/
@[dart_ring_theorem]
theorem T_101226 : P_66.left R ∧ P_104.right R → P_79.left R :=
  fun ⟨h66, h104⟩ => (LeftPIRFPF.fpf_of_P_104_right h66 h104).1

/-- Mirror of `T_101226`: *a right principal ideal ring that is left distributive is right FPF.* -/
theorem T_101226_mirror : P_66.right R ∧ P_104.left R → P_79.right R :=
  fun ⟨h66, h104⟩ => T_101226 (R := Rᵐᵒᵖ) ⟨h66, P_104.well_defined (RingEquiv.opOp R) h104⟩

end DartLean
