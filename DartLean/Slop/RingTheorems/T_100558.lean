module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100558` — right distributive ∧ subdirectly irreducible ⟹ right uniform

**Citation** (`T_100558/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998) (DaRT `PUB_000003`), 5.30(3) with `B = 0` ("if `B` is a ∩-irreducible ideal of a
right distributive ring `A`, then `A/B` is right uniform"; a ring is ∩-irreducible when any two
nonzero ideals meet, which holds in a subdirectly irreducible ring).

**Proof** (`DistributiveHelpers.P_105_left_of_P_178`, left-handed).  For a left ideal `L` of a
left distributive ring, `C(L) = {x | Rx ∩ L = 0}` is the largest left ideal disjoint from `L`
(distributivity), and it is two-sided: if `z = c x r ∈ L` then `w = c x` has `Rw ∩ R(wr) = 0`,
and Stephenson's criterion forces `wr = 0`.  If `I ∩ J = 0` with `I, J ≠ 0`, then `C(J) ⊇ I` and
`C(C(J)) ⊇ J` are disjoint nonzero two-sided ideals, so the monolith is `0`.  Only "any two
nonzero ideals meet" is used.
-/

variable {R : Type u} [Ring R]

/-- **T_100558, left-handed mirror** (`2:104 ∧ 0:178 ⟹ 2:105`). -/
theorem T_100558_left : P_104.left R ∧ P_178 R → P_105.left R :=
  fun ⟨h104, h178⟩ => DistributiveHelpers.P_105_left_of_P_178 h104 h178

/-- **T_100558** (matching `T_100558/LOG.yaml`, `3:104 ∧ 0:178 ⟹ 3:105`): *a right distributive
subdirectly irreducible ring is right uniform.* -/
@[dart_ring_theorem]
theorem T_100558 : P_104.right R ∧ P_178 R → P_105.right R :=
  fun ⟨h104, h178⟩ => T_100558_left (R := Rᵐᵒᵖ)
    ⟨h104, (SymmetricRingProperty.symmetric_iff' R P_178).mp h178⟩

end DartLean
