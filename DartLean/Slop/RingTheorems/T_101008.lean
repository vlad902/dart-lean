module

public import DartLean.Slop.FPF.DuoFPFIkedaNakayama

@[expose] public section

universe u

namespace DartLean

/-! # `T_101008` — left duo ∧ right FPF ⟹ right Ikeda–Nakayama

No citation: this project's own proof.

**Proof.**  `DuoFPFIN.P_106_left_of_P_79_left` (see `T_101007`) applied to `Rᵐᵒᵖ`; the
duo condition on the other side also makes the ring semicommutative modulo every two-sided ideal
(`DuoFPFIN.semicomm_of_P_84_right`: `r y = y s`).
-/

variable {R : Type u} [Ring R]

/-- **T_101008** (`2:84 ∧ 3:79 ⟹ 3:106`). -/
@[dart_ring_theorem]
theorem T_101008 : P_84.left R ∧ P_79.right R → P_106.right R := fun ⟨h84, h79⟩ =>
  DuoFPFIN.P_106_left_of_P_79_left (R := Rᵐᵒᵖ) h79
    (DuoFPFIN.semicomm_of_P_84_right (RingProperty.right_op_of_left R h84))

/-- **T_101008, mirror** (`3:84 ∧ 2:79 ⟹ 2:106`). -/
theorem T_101008_left : P_84.right R ∧ P_79.left R → P_106.left R := fun ⟨h84, h79⟩ =>
  DuoFPFIN.P_106_left_of_P_79_left h79 (DuoFPFIN.semicomm_of_P_84_right h84)

end DartLean
