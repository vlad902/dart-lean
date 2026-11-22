module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100559` — right distributive ∧ top regular ⟹ right Bezout

**Citation** (`T_100559/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998) (DaRT `PUB_000003`), Proposition 9.58(1), "⟹" (right distributive with `A/J(A)`
regular ⟹ right Bezout with `A/J(A)` strongly regular).

**Proof** (`DistributiveHelpers.P_67_left_of_P_31`, left-handed; independent of Tuganbaev's
3.33/5.14 route).  Maximal left ideals `M` of a left distributive ring are two-sided, completely
prime and satisfy a local Ore condition (`DistributiveArmendariz.satData`).  For `x₁, x₂`, take
Stephenson's `ε x₁ = c x₂`, `(1 - ε) x₂ = d x₁`, choose `x` with `ε x ε ≡ ε (mod J)`, and put
`e = ε x`, `y = e x₂ + (1 - e) x₁`.  At each `M`: if `ε ∉ M` then `1 - e ∈ M`; if `ε ∈ M` then
`e ∈ M`.  Two local Ore steps then give `g ∉ M` with `g xᵢ ∈ R y`, so the colon left ideals
`(Ry : xᵢ)` lie in no maximal left ideal and `R x₁ + R x₂ = R y`.
-/

variable {R : Type u} [Ring R]

/-- **T_100559, left-handed mirror** (`2:104 ∧ 0:31 ⟹ 2:67`). -/
theorem T_100559_left : P_104.left R ∧ P_31 R → P_67.left R :=
  fun ⟨h104, h31⟩ => DistributiveHelpers.P_67_left_of_P_31 h104 h31

/-- **T_100559** (matching `T_100559/LOG.yaml`, `3:104 ∧ 0:31 ⟹ 3:67`): *a right distributive ring
with `R/J(R)` von Neumann regular is right Bezout.* -/
@[dart_ring_theorem]
theorem T_100559 : P_104.right R ∧ P_31 R → P_67.right R :=
  fun ⟨h104, h31⟩ => T_100559_left (R := Rᵐᵒᵖ)
    ⟨h104, (SymmetricRingProperty.symmetric_iff' R P_31).mp h31⟩

end DartLean
