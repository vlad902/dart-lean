module

public import DartLean.Slop.Distributive.DistributiveMaxDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100312` — a right Noetherian right distributive ring is right duo

**Citation** (`T_100312/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), 7.27(3), proof, p. 170: "right distributive right Noetherian rings are right
invariant" (= right duo), from 7.27(1)–(2).

The statement is exactly the entry (side `3 ∧ 3 ⟹ 3`), with its mirror `T_100312_left`; no
generalization.  The proof is `DistributiveMaxDuo.P_84_left_of_P_64_left`: in a left Noetherian
ring every `F/H` (`H < F` left ideals) has a maximal submodule, and Tuganbaev's 7.27(1) argument
(via 3.47) then makes every left ideal two-sided. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100312` (left-handed form): *left Noetherian ∧ left distributive ⟹ left duo*. -/
theorem T_100312_left : P_64.left R ∧ P_104.left R → P_84.left R := fun h =>
  DistributiveMaxDuo.P_84_left_of_P_64_left h.2 h.1

/-- **T_100312** (DaRT side codes `3 ∧ 3 ⟹ 3`): *right Noetherian ∧ right distributive ⟹ right
duo*. -/
@[dart_ring_theorem]
theorem T_100312 : P_64.right R ∧ P_104.right R → P_84.right R :=
  T_100312_left (R := Rᵐᵒᵖ)

end DartLean
