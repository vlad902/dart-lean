module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100555` — right distributive ∧ left uniform ⟹ right Ore

**Citation** (`T_100555/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998) (DaRT `PUB_000003`), 9.36 ("a right distributive left uniform ring is a right order
in a right distributive ring"; a right order is exactly a right Ore ring), proved via 9.32.

**Proof** (`DistributiveHelpers.P_94_left_of_P_105_right`, left-handed).  By 5.30(5) (`T_100556`)
the ring is uniform on both sides.  Then `P₁ = {x | l(x) ≠ 0}` and `P₂ = {x | r(x) ≠ 0}` are
additive subgroups closed under right multiplication whose union is the set of non-regular
elements.  For regular `s` and any `a`, Stephenson's `α a ∈ R s`, `(1 - α) s = q a` show that the
colon left ideal `D = {y | y a ∈ R s}` lies in neither `Pᵢ` (else `1 - α, α ∈ Pᵢ`), and a group is
not a union of two proper subgroups, so `D` contains a regular element.
-/

variable {R : Type u} [Ring R]

/-- **T_100555, left-handed mirror** (`2:104 ∧ 3:105 ⟹ 2:94`). -/
theorem T_100555_left : P_104.left R ∧ P_105.right R → P_94.left R :=
  fun ⟨h104, h105⟩ => DistributiveHelpers.P_94_left_of_P_105_right h104 h105

/-- **T_100555** (matching `T_100555/LOG.yaml`, `3:104 ∧ 2:105 ⟹ 3:94`): *a right distributive left
uniform ring is right Ore.* -/
@[dart_ring_theorem]
theorem T_100555 : P_104.right R ∧ P_105.left R → P_94.right R :=
  fun ⟨h104, h105⟩ => T_100555_left (R := Rᵐᵒᵖ) ⟨h104, RingProperty.right_op_of_left R h105⟩

end DartLean
