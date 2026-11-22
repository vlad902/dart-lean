module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100556` — right distributive ∧ left uniform ⟹ right uniform

**Citation** (`T_100556/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998) (DaRT `PUB_000003`), 5.30(5) with `B = 0` ("if `A/B` is a left uniform factor ring
of a right distributive ring `A`, then `A/B` is uniform"); also the first step of 9.36.

**Proof** (`DistributiveHelpers.P_105_left_of_P_105_right`, left-handed).  If `Ru ∩ Rv = 0` with
`u, v ≠ 0`, Stephenson's criterion gives `t` with `t u = 0` and `(1 - t) v = 0`.  Right uniformity
gives `u a = v b ≠ 0`; but `v b = t v b = t u a = 0`.
-/

variable {R : Type u} [Ring R]

/-- **T_100556, left-handed mirror** (`2:104 ∧ 3:105 ⟹ 2:105`). -/
theorem T_100556_left : P_104.left R ∧ P_105.right R → P_105.left R :=
  fun ⟨h104, h105⟩ => DistributiveHelpers.P_105_left_of_P_105_right h104 h105

/-- **T_100556** (matching `T_100556/LOG.yaml`, `3:104 ∧ 2:105 ⟹ 3:105`): *a right distributive left
uniform ring is right uniform.* -/
@[dart_ring_theorem]
theorem T_100556 : P_104.right R ∧ P_105.left R → P_105.right R :=
  fun ⟨h104, h105⟩ => T_100556_left (R := Rᵐᵒᵖ) ⟨h104, RingProperty.right_op_of_left R h105⟩

end DartLean
