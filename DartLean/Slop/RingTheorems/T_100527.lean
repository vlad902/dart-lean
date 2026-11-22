module

public import DartLean.Slop.Distributive.DistributiveOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100527` — a semiperfect right distributive ring is right Ore

**Citation** (`T_100527/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
5.14(1) (idempotents of a distributive ring are central) and 1.21 (a local distributive ring is a
chain ring), together with G. Marks and R. Mazurek, *Annelidan rings*, Forum Math. 28 (2016)
923–941, Theorem 3.1 (in a right chain ring the right zero-divisors form an ideal).

**Proof** (`P_94_of_P_25_of_P_104`, all left-handed, then `Rᵐᵒᵖ`).
* `1 = ∑ eᵢ` with orthogonal local idempotents (semiperfect), all central
  (`isCentral_of_isIdempotentElem_of_distrib`), each corner `eᵢR` a chain ring (`corner_comparable`).
* In a local chain corner the left zero-divisors are closed under right multiplication
  (`DistributiveOre.exists_mul_mul_eq_zero`, Marks–Mazurek's `xax` argument), so in `e s = u (e r)`
  with `s` regular the factor `u` is regular in the corner: the Ore condition holds in each corner
  (`exists_corner_ore`) and the corner solutions add up.
-/

variable {R : Type u} [Ring R]

/-- **T_100527**: semiperfect ∧ right distributive ⟹ right Ore. -/
@[dart_ring_theorem]
theorem T_100527 : P_25 R ∧ P_104.right R → P_94.right R := fun ⟨h25, h104⟩ =>
  P_94_of_P_25_of_P_104 (R := Rᵐᵒᵖ) ((SymmetricRingProperty.symmetric_iff' R P_25).mp h25) h104

/-- Mirror of **T_100527**: semiperfect ∧ left distributive ⟹ left Ore. -/
theorem T_100527_left : P_25 R ∧ P_104.left R → P_94.left R := fun ⟨h25, h104⟩ =>
  P_94_of_P_25_of_P_104 h25 h104

end DartLean
