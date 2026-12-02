module

public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.RingTheorems.T_101377

/-! # Finite uniform dimension and semiperfectness in a distributive dual ring

The simple left ideals indexed by maximal left ideals are independent. Their complementary
ideals also have nonzero independent right annihilators as right ideals. Thus finiteness of
uniform dimension on either side suffices. The resulting finite set of maximal left ideals
gives idempotent separators and semiperfectness. For the converse, a semiperfect left
distributive ring already has finite left uniform dimension. No published source for the exact
equivalence is known.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101529 :
    (P_104.left R ∧ P_91.left R ∧ (P_85.left R ∨ P_85.right R)) ↔
      (P_104.left R ∧ P_91.left R ∧ P_25 R) := by
  constructor
  · rintro ⟨hd, hdual, h85⟩
    exact ⟨hd, hdual, DistributiveDual.semiperfect_of_uniformDim hd hdual h85⟩
  · rintro ⟨hd, hdual, h25⟩
    exact ⟨hd, hdual, Or.inl (SemilocalDistributiveOre.P_85_left hd h25.1)⟩

theorem T_101529_right :
    (P_104.right R ∧ P_91.right R ∧ (P_85.left R ∨ P_85.right R)) ↔
      (P_104.right R ∧ P_91.right R ∧ P_25 R) := by
  have hopp : P_85.right Rᵐᵒᵖ ↔ P_85.left R :=
    (RingProperty.left_iff_right_op R).symm
  have hsym : P_25 Rᵐᵒᵖ ↔ P_25 R := (SymmetricRingProperty.symmetric_iff R P_25).symm
  have he := T_101529 (R := Rᵐᵒᵖ)
  change (P_104.right R ∧ P_91.right R ∧ (P_85.right R ∨ P_85.right Rᵐᵒᵖ)) ↔
    (P_104.right R ∧ P_91.right R ∧ P_25 Rᵐᵒᵖ) at he
  rw [hopp, or_comm, hsym] at he
  exact he

end DartLean
