module

public import DartLean.Slop.Localization.OreOfRegularUnits

@[expose] public section

namespace DartLean

/-! # `T_100374` — a right duo ring is right Ore

**Proof.** Left-handed form (`P_94_left_of_P_84_left`): for regular `s` and any `r`, the left
ideal `R s` is two-sided, so `s r = r' s` for some `r'`, which is the left Ore condition with
denominator `s`. The right-handed rule is this at `Rᵐᵒᵖ`.

The statement is exactly the entry. The helper `P_94_left_of_forall_mul_mem` records the more
general form from the entry (`sR ⊆ Rs` for every regular `s` suffices), which DaRT cannot state. -/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_100374 : P_84.right R → P_94.right R :=
  P_94_left_of_P_84_left (R := Rᵐᵒᵖ)

end DartLean
