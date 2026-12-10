module

public import DartLean.Slop.RingTheorems.T_101992

@[expose] public section

/-! # T_102002 — Right FPF exchange rings are left Ore

The opposite Ore equation follows by choosing the hull vector on which the original
denominator acts as the prescribed numerator. The free cyclic hull submodule then
gives the new denominator and numerator as the coordinates of (1) and that vector.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- The opposite-ring form of T_102002. -/
theorem T_102002_left (h : P_47 R ∧ P_79.left R) : P_94.right R :=
  (P_94_both_of_exchange_of_leftFPF h.1 h.2).2

/-- A right FPF exchange ring is left Ore. -/
@[dart_ring_theorem]
theorem T_102002 (h : P_47 R ∧ P_79.right R) : P_94.left R :=
  P_94.well_defined (RingEquiv.opOp R).symm
    (T_102002_left ⟨P_47.symmetric h.1, h.2⟩)

end DartLean
