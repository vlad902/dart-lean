module

public import DartLean.Slop.FPF.FPFHullDimension

@[expose] public section

/-! # Right FPF with right annihilator ACC gives finite right uniform dimension

For each independent two-sided ideal, the FPF trace yields an element
separating it from the other ideals. Infinitely many such ideals give strict
annihilator chains. The injective hull transfer then bounds uniform dimension.
-/

namespace DartLean

@[dart_ring_theorem]
theorem T_101990 {R : Type*} [Ring R] : P_79.right R ∧ P_89.right R → P_85.right R :=
  fun ⟨h79, h89⟩ => FPFHullDimension.P_85_left_of_P_89_left (R := Rᵐᵒᵖ) h79 h89

end DartLean
