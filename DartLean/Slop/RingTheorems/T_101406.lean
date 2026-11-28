module

public import DartLean.Slop.Distributive.PowerDenominator

@[expose] public section

namespace DartLean

/-! # T_101406

Right distributive PI rings are right Ore. The stronger power-denominator property follows
from its prime-factor version via two successive Stephenson splits.
-/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101406 : P_104.right R ∧ P_51 R → P_94.right R :=
  fun ⟨hd, hpi⟩ => PowerDenominator.P_94_right hd hpi

theorem T_101406_mirror : P_104.left R ∧ P_51 R → P_94.left R :=
  fun ⟨hd, hpi⟩ => PowerDenominator.P_94_left hd hpi

end DartLean
