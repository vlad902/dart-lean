module

public import DartLean.Slop.FPF.LeftPIRFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101227` — left principal ideal ring ∧ right distributive ⟹ right FPF

**Proof**: the right half of `LeftPIRFPF.fpf_of_P_104_right`; see `T_101226` for the argument
(QF Artinian factors; prime factors are domains that are duo, Ore and Bezout on both sides, FPF by
`T_100774`).  Citation: none found; the rule is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101227** (matching `T_101227/LOG.yaml`, side codes `2:66 ∧ 3:104 ⟹ 3:79`): *a left
principal ideal ring that is right distributive is right FPF.* -/
@[dart_ring_theorem]
theorem T_101227 : P_66.left R ∧ P_104.right R → P_79.right R :=
  fun ⟨h66, h104⟩ => (LeftPIRFPF.fpf_of_P_104_right h66 h104).2

/-- Mirror of `T_101227`: *a right principal ideal ring that is left distributive is left FPF.* -/
theorem T_101227_mirror : P_66.right R ∧ P_104.left R → P_79.left R :=
  fun ⟨h66, h104⟩ => P_79.well_defined (RingEquiv.opOp R).symm
    (T_101227 (R := Rᵐᵒᵖ) ⟨h66, P_104.well_defined (RingEquiv.opOp R) h104⟩)

end DartLean
