module

public import DartLean.Slop.Distributive.DistributiveMaxDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100311` — a right distributive right max ring is right duo

**Citation** (`T_100311/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), 7.27(1)–(2), p. 170: a right distributive ring all of whose subdirectly
indecomposable cyclic right modules are semi-Noetherian is right invariant (= right duo).  Over a
right max ring every nonzero module has a maximal submodule, which is all the proof of 7.27(1)
uses (the subquotient `F/H` there must have a maximal submodule).

The statement is exactly the entry (side `3 ∧ 3 ⟹ 3`), with its mirror `T_100311_left`; no
generalization.  The proof is `DistributiveMaxDuo.P_84_left_of_P_148_left`: for a left ideal `H`
and `F` the intersection of the two-sided ideals containing it, a maximal submodule `G` of `F`
above `H` would be two-sided by Tuganbaev 3.47 (`(F/G)²` is not distributive), contradicting the
minimality of `F`. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100311` (left-handed form): *left distributive ∧ left max ring ⟹ left duo*. -/
theorem T_100311_left : P_104.left R ∧ P_148.left R → P_84.left R := fun h =>
  DistributiveMaxDuo.P_84_left_of_P_148_left h.1 h.2

/-- **T_100311** (DaRT side codes `3 ∧ 3 ⟹ 3`): *right distributive ∧ right max ring ⟹ right duo*. -/
@[dart_ring_theorem]
theorem T_100311 : P_104.right R ∧ P_148.right R → P_84.right R :=
  T_100311_left (R := Rᵐᵒᵖ)

end DartLean
