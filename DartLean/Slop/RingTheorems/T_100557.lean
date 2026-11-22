module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100557` — right distributive ∧ right Rickart ⟹ right Ore

**Citation** (`T_100557/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998) (DaRT `PUB_000003`), Theorem 7.20 (1)⟹(4): a right distributive ring that is right
or left Rickartian is a right order in a strongly regular ring.

**Proof** (`DistributiveHelpers.P_94_left_of_P_72_left`, left-handed).  Idempotents are central
(Tuganbaev 5.14(1)), so `x² = 0` forces `x = 0` (`x ∈ l(x) = Re` and `e x = 0`), and the ring is
reversible.  For regular `s` and any `a`, Stephenson gives `σ a = h s`, `(1 - σ) s = g a`; with
`l(σ) = Re`, the element `u = σ + e g` has `u a = (h + e) s` and is regular.

The variant with the *left* Rickart hypothesis (`3:104 ∧ 2:72 ⟹ 3:94`) follows: under right
distributivity the ring is then reduced and both Rickart conditions coincide
(`DistributiveHelpers.P_72_left_of_P_72_right`, left-handed); `3:104 ∧ 2:72 ⟹ 3:72` is
already subsumed in DaRT, so no separate row is needed.
-/

variable {R : Type u} [Ring R]

/-- **T_100557, left-handed mirror** (`2:104 ∧ 2:72 ⟹ 2:94`). -/
theorem T_100557_left : P_104.left R ∧ P_72.left R → P_94.left R :=
  fun ⟨h104, h72⟩ => DistributiveHelpers.P_94_left_of_P_72_left h104 h72

/-- **T_100557** (matching `T_100557/LOG.yaml`, `3:104 ∧ 3:72 ⟹ 3:94`): *a right distributive right
Rickart ring is right Ore.* -/
@[dart_ring_theorem]
theorem T_100557 : P_104.right R ∧ P_72.right R → P_94.right R :=
  T_100557_left (R := Rᵐᵒᵖ)

end DartLean
