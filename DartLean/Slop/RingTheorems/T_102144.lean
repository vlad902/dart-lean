module

public import DartLean.Slop.Divisibility.BezoutAnnihilatorSeparation
public import DartLean.Slop.RingTheorems.T_113
public import DartLean.Slop.Regular.StablyFiniteLifting

@[expose] public section

/-! # Left Bézout and ACC on left annihilators imply stable finiteness

The left fraction ring at elements with zero left annihilator is left Bézout
and has semisimple radical quotient. Its left uniform dimension is finite,
so it is stably finite. The image of the original ring inherits stable
finiteness, which lifts across the localization kernel in the Jacobson radical.
No published source for the full implication is known.
-/

namespace DartLean

open BezoutAnnihilatorLocalization OreLocalization

variable {R : Type*} [Ring R]

/-- Every left Bézout ring with ACC on left annihilators is stably finite. -/
@[dart_ring_theorem]
theorem T_102144 : P_67.left R ∧ P_89.left R → P_42 R := by
  rintro ⟨hb, hacc⟩
  let : IsBezout R := hb
  obtain ⟨ore⟩ := nonempty_oreSet hacc
  let : OreSet (nonZeroDivisorsRight R) := ore
  have : IsSemisimpleRing (S R) := isSemisimpleRing_S hacc
  have hart : IsArtinianRing (S R) := inferInstance
  have hQ : P_85.left (Q R) := T_100720 ⟨hart, isBezout_oreLocalization⟩
  have : IsStablyFiniteRing (Q R) := T_113_core hQ
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ?_
  have : M.IsMaximal := hM
  exact ⟨kernel R, inferInstance, (kernel_le_jacobson hacc).trans (Ring.jacobson_le_of_isMaximal M),
    IsStablyFiniteRing.of_injective (RingHom.kerLift (ι R)) (RingHom.kerLift_injective _)⟩

/-- The opposite-ring version of `T_102144`. -/
theorem T_102144_right : P_67.right R ∧ P_89.right R → P_42 R :=
  fun h => (P_42.symmetric_iff R).mpr (T_102144 (R := Rᵐᵒᵖ) h)

end DartLean
