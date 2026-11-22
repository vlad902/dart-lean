module

public import DartLean.Slop.Socle.VRingRightNonsingularHelpers
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100796` — right V ∧ left ACC on principal ideals ⟹ right nonsingular

**Proof** (this project's own; a search of the held V-ring / fully idempotent literature found no
source).  Let `R` be right V and `z ∈ Z_r(R)` (right singular ideal, two-sided).  Full right
idempotence gives, for each `x ∈ Z_r`, some `x' ∈ RxR ⊆ Z_r` with `x = x x'`.  Iterating from
`w₀ = z` gives `wₙ = wₙ wₙ₊₁` with all `wₙ ∈ Z_r`, so `R w₀ ⊆ R w₁ ⊆ ⋯`.  By ACC on principal
left ideals some `R wₙ₊₁ = R wₙ`, i.e. `wₙ₊₁ = a wₙ`, whence `wₙ₊₁² = a wₙ wₙ₊₁ = a wₙ = wₙ₊₁`.  An
idempotent of `Z_r` is `0`, so `wₙ₊₁ = 0`, and descending (`wₖ = wₖ wₖ₊₁`) gives `z = 0`.  Only
full right idempotence of the V hypothesis is used.

The Lean proof works left-handed in `Rᵐᵒᵖ`
(`VRingRightNonsingular.isLeftNonsingular_of_acc`). -/

variable {R : Type u} [Ring R]

/-- **T_100796** (DaRT side codes `3:75 ∧ 2:88 ⟹ 3:73`): a right V ring with ACC on principal left
ideals is right nonsingular. -/
@[dart_ring_theorem]
theorem T_100796 : P_75.right R ∧ P_88.left R → P_73.right R := fun ⟨hV, hA⟩ =>
  VRingRightNonsingular.isLeftNonsingular_of_acc hV
    (VRingRightNonsingular.acc_op_of_P_88_left hA)

/-- **T_100796, mirror** (`2:75 ∧ 3:88 ⟹ 2:73`): a left V ring with ACC on principal right ideals is
left nonsingular. -/
theorem T_100796_left : P_75.left R ∧ P_88.right R → P_73.left R := fun ⟨hV, hA⟩ =>
  (RingProperty.left_iff_right_op (P := P_73) R).mpr
    (T_100796 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op (P := P_75) R).mp hV, hA⟩)

end DartLean
