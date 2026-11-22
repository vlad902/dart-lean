module

public import DartLean.Slop.FPF.LeftPIRFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101225` — left principal ideal ring ∧ right serial ⟹ right FPF

**Proof**: the right half of `LeftPIRFPF.fpf_of_P_77_right`; see `T_101224` for the argument (QF
Artinian factors; prime factors are FPF on the left through a full corner that is a Noetherian
two-sided chain domain, and on the right by `T_101221`, semiperfect ∧ semiprime ∧ left FPF ⟹
right FPF).  Citation: none found; the rule is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101225** (matching `T_101225/LOG.yaml`, side codes `2:66 ∧ 3:77 ⟹ 3:79`): *a left
principal ideal ring that is right serial is right FPF.* -/
@[dart_ring_theorem]
theorem T_101225 : P_66.left R ∧ P_77.right R → P_79.right R :=
  fun ⟨h66, h77⟩ => (LeftPIRFPF.fpf_of_P_77_right h66 h77).2

/-- Mirror of `T_101225`: *a right principal ideal ring that is left serial is left FPF.* -/
theorem T_101225_mirror : P_66.right R ∧ P_77.left R → P_79.left R :=
  fun ⟨h66, h77⟩ => P_79.well_defined (RingEquiv.opOp R).symm
    (T_101225 (R := Rᵐᵒᵖ) ⟨h66, P_77.well_defined (RingEquiv.opOp R) h77⟩)

end DartLean
