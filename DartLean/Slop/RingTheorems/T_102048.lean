module

public import DartLean.Slop.Distributive.SerialCSOre

@[expose] public section

/-! # Left serial CS rings are left Ore

An essential hull in a pair of Peirce summands gives the divisibility comparison
needed to reduce regular elements to monomial form. A permutation power gives a diagonal
denominator, for which uniserial columns supply a common left multiple. On the other side
the same diagonalization works modulo the right singular ideal, and uniform right rows
supply cancellation for the factors of the diagonal denominator.
This proof adapts Tuganbaev's Peirce reduction (*Semidistributive Modules and Rings*, 11.53
and 11.70).
-/

namespace DartLean

@[dart_ring_theorem]
theorem T_102048 {R : Type*} [Ring R] :
    P_77.left R ∧ (P_110.left R ∨ P_110.right R) → P_94.left R :=
  fun ⟨hl, hc⟩ => hc.elim (SerialCSOre.leftOre_of_leftCS hl) (SerialCSOre.leftOre_of_rightCS hl)

theorem T_102048_right {R : Type*} [Ring R] :
    P_77.right R ∧ (P_110.left R ∨ P_110.right R) → P_94.right R := by
  rintro ⟨hl, hc⟩
  apply (RingProperty.right_iff_left_op R (P := P_94)).mpr
  refine T_102048 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R (P := P_77)).mp hl, ?_⟩
  exact hc.elim (fun h => Or.inr (P_110.right_op_of_left R h)) Or.inl

end DartLean
