module

public import DartLean.Slop.FPF.FPFExchangeCyclicHull
public import DartLean.Slop.FPF.FPFExchangeOre

@[expose] public section

/-! # T_101992 — FPF exchange rings are Ore on both sides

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

/-- An exchange ring that is FPF on either side is Ore on both sides. -/
@[dart_ring_theorem]
theorem T_101992 (h : P_47 R ∧ (P_79.left R ∨ P_79.right R)) : P_94.left R ∧ P_94.right R := by
  obtain ⟨h47, h79⟩ := h
  rcases h79 with hL | hR
  · exact P_94_both_of_exchange_of_leftFPF h47 hL
  · obtain ⟨h1, h2⟩ := P_94_both_of_exchange_of_leftFPF (R := Rᵐᵒᵖ) (P_47.symmetric h47) hR
    exact ⟨P_94.well_defined (RingEquiv.opOp R).symm h2, h1⟩

end DartLean
