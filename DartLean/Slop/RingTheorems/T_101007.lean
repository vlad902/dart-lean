module

public import DartLean.Slop.FPF.DuoFPFIkedaNakayama

@[expose] public section

universe u

namespace DartLean

/-! # `T_101007` — one-sided duo ∧ right FPF ⟹ right Ikeda–Nakayama

"ring is duo on the left or right AND ring is finitely pseudo-Frobenius on the right ===> ring is
Ikeda-Nakayama on the right".

No citation: this project's own proof. It contains commutative ∧ FPF ⟹ IN.

**Proof** (`DuoFPFIN.P_106_left_of_P_79_left`, left-handed; applied to `Rᵐᵒᵖ`).  For
`a ∈ r(B ∩ C)` the pushout of `B + C → R`, `b + c ↦ b a`, along `B + C ⊆ R` is a faithful
2-generated module; the FPF test writes `1` through maps out of it, each landing in
`{y | a y ∈ r(B) + r(C)}`.  A ring that is duo on either side is semicommutative modulo every
two-sided ideal, so that set is a two-sided ideal and contains `1`: for duo on the same side as
FPF this is `DuoFPFIN.semicomm_of_P_84_left`, for duo on the other side
`DuoFPFIN.semicomm_of_P_84_right` (`r y = y s`).
The extension criterion behind the last step is Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*,
J. Algebra 226 (2000) 1001–1010, Prop. 1; FPF enters only through "a f.g. faithful module has
trace `R`" (Faith–Page, *FPF Ring Theory*, LMS LN 88 (1984), 1.1A).
-/

variable {R : Type u} [Ring R]

/-- **T_101007** (`4:84 ∧ 3:79 ⟹ 3:106`). -/
@[dart_ring_theorem]
theorem T_101007 : (P_84.left R ∨ P_84.right R) ∧ P_79.right R → P_106.right R
  | ⟨.inl h84, h79⟩ =>
    DuoFPFIN.P_106_left_of_P_79_left (R := Rᵐᵒᵖ) h79
      (DuoFPFIN.semicomm_of_P_84_right (RingProperty.right_op_of_left R h84))
  | ⟨.inr h84, h79⟩ =>
    DuoFPFIN.P_106_left_of_P_79_left (R := Rᵐᵒᵖ) h79 (DuoFPFIN.semicomm_of_P_84_left h84)

/-- **T_101007, mirror** (`4:84 ∧ 2:79 ⟹ 2:106`). -/
theorem T_101007_left : (P_84.left R ∨ P_84.right R) ∧ P_79.left R → P_106.left R
  | ⟨.inl h84, h79⟩ =>
    DuoFPFIN.P_106_left_of_P_79_left h79 (DuoFPFIN.semicomm_of_P_84_left h84)
  | ⟨.inr h84, h79⟩ =>
    DuoFPFIN.P_106_left_of_P_79_left h79 (DuoFPFIN.semicomm_of_P_84_right h84)

end DartLean
