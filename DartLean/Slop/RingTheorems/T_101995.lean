module

public import DartLean.Slop.Distributive.DistributiveACCPAnnihilator

@[expose] public section

/-! # Right annihilator ACC in left distributive rings with left ACCP

A uniform quotient argument gives semicommutativity. Left ACCP then makes the minimal
completely prime spectrum finite, both in the ring and in each quotient by a point
annihilator. This gives a decomposition into primary points and DCC on left annihilators.
-/

namespace DartLean

universe u

/-- Left ACC on principal ideals and left distributivity imply ACC on right annihilators. -/
@[dart_ring_theorem]
theorem T_101995 {R : Type u} [Ring R] : P_88.left R ∧ P_104.left R → P_89.right R :=
  fun ⟨hacc, hd⟩ => T_120.mpr (DistributiveACCPAnnihilator.P_90_left hd hacc)

end DartLean
