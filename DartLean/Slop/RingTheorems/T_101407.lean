module

public import DartLean.Slop.Distributive.SemicommutativeCSOre

@[expose] public section

namespace DartLean

/-! # T_101407

A right distributive semicommutative ring that is CS on either side is right Ore.
-/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101407 : P_104.right R ∧ P_32 R ∧ (P_110.left R ∨ P_110.right R) → P_94.right R :=
  fun ⟨hd, hsc, hcs⟩ => SemicommutativeCSOre.right_of_cs hd hsc hcs

end DartLean
