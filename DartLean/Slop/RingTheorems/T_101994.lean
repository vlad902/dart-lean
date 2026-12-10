module

public import DartLean.Slop.FPF.FPFHullDimension

@[expose] public section

/-! # Right FPF right Kasch rings have finite right uniform dimension

Two disjoint nonzero two-sided ideals have comaximal annihilators, by
the trace of their faithful pair of cyclic quotients. The number of primitive
ideals of a right FPF right Kasch ring therefore bounds every independent
family of two-sided ideals. Apply the injective hull transfer.
-/

namespace DartLean

@[dart_ring_theorem]
theorem T_101994 {R : Type*} [Ring R] : P_79.right R ∧ P_81.right R → P_85.right R :=
  fun ⟨h79, h81⟩ => FPFHullDimension.P_85_left_of_P_81_left (R := Rᵐᵒᵖ) h79 h81

end DartLean
