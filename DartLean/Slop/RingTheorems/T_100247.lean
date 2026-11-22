module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_122.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100247` — a Noetherian domain is a Mori domain

**Citation** (`T_100247/CITE.yaml`): P.-J. Cahen, M. Fontana, S. Frisch and S. Glaz, *Open
problems in commutative ring theory*, in *Commutative Algebra: Recent Advances in Commutative
Rings, Integer-Valued Polynomials, and Polynomial Functions*, Springer (2014), remark under
Problem 32, p. 13 (Noetherian domains are Mori domains).

**Statement vs entry:** same.  Proof: ACC on all ideals restricts to the nonzero divisorial ones.
Only `P_64.left` is used (for a commutative ring both sides agree). -/

variable {R : Type u} [Ring R]

/-- **T_100247**: commutative ∧ Noetherian (both sides) ∧ domain ⟹ Mori domain. -/
@[dart_ring_theorem]
theorem T_100247 : P_1 R ∧ (P_64.left R ∧ P_64.right R) ∧ P_8 R → P_122 R := by
  dsimp only [P_1, P_8, P_64, P_122, RingProperty.left, SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, ⟨hnoeth, -⟩, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, ?_⟩
  have : IsNoetherianRing R := hnoeth
  infer_instance

end DartLean
