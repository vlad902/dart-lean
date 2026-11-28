module

public import DartLean.Slop.FPF.SemiregularCoherent

@[expose] public section

namespace DartLean

/-! # T_101399

Semiregular FPF rings with opposite-side coherence are stably finite.
-/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101399 : P_50 R ∧ P_79.left R ∧ P_87.right R → P_42 R :=
  fun ⟨h50, h79, h87⟩ => FPFSemiregularCoherent.isStablyFiniteRing_of_left h50 h79 h87

end DartLean
