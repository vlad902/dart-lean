module

public import DartLean.Slop.FPF.FPFExchangeCyclicHull
public import DartLean.Slop.FPF.FPFExchangeOre

@[expose] public section

/-! # T_101992 — Right FPF exchange rings are right Ore

In the left-handed core, the cyclic submodule of the injective hull containing (1)
and a preimage of (r) under multiplication by the denominator gives a principal
left ideal containing the original denominator. Finite detection in the simple right
modules makes the coefficient regular, and stable range one gives the Ore equation.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- Both Ore conditions for a left FPF exchange ring. -/
theorem P_94_both_of_exchange_of_leftFPF (h47 : P_47 R) (h79 : P_79.left R) :
    P_94.left R ∧ P_94.right R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact FPFExchangeOre.bilateral_of_cyclic_hull hι h47 h79
    (FPFExchangeHull.exists_generator h47 h79 hι)

/-- The opposite-ring form of T_101992. -/
theorem T_101992_left (h : P_47 R ∧ P_79.left R) : P_94.left R :=
  (P_94_both_of_exchange_of_leftFPF h.1 h.2).1

/-- A right FPF exchange ring is right Ore. -/
@[dart_ring_theorem]
theorem T_101992 (h : P_47 R ∧ P_79.right R) : P_94.right R :=
  T_101992_left ⟨P_47.symmetric h.1, h.2⟩

end DartLean
