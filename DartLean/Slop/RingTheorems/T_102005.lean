module

public import DartLean.Slop.FPF.FPFHullDimension

@[expose] public section

/-! # Opposite-side finite uniform dimension in left FPF rings

In a left FPF ring, infinite left uniform dimension forces an infinite
independent family of nonzero two-sided ideals via the injective hull.
The same family is independent on the right, contradicting finite right
uniform dimension.
-/

namespace DartLean

@[dart_ring_theorem]
theorem T_102005 {R : Type*} [Ring R] : P_79.left R ∧ P_85.right R → P_85.left R :=
  fun ⟨h79, h85⟩ => FPFHullDimension.P_85_left_of_P_85_right h79 h85

end DartLean
