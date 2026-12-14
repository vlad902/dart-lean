module

public import DartLean.Slop.FPF.ArmendarizIN

@[expose] public section

/-! # Armendariz left FPF rings are Ikeda–Nakayama on both sides

Traces of faithful two-generator quotients, together with the linear Armendariz
identity, force maps between disjoint left ideals to vanish. Maximal disjoint
left ideals then split into central summands. These summands decompose each
annihilator of an intersection into the required sum, on either side.
-/

namespace DartLean

@[dart_ring_theorem]
theorem T_102217 {R : Type*} [Ring R] :
    P_155 R ∧ P_79.left R → P_106.left R ∧ P_106.right R :=
  fun ⟨ha, hf⟩ => ⟨ArmendarizFPF.left_IN ha hf, ArmendarizFPF.right_IN ha hf⟩

/-- The opposite-ring form of `T_102217`. -/
theorem T_102217_right {R : Type*} [Ring R] :
    P_155 R ∧ P_79.right R → P_106.left R ∧ P_106.right R := by
  rintro ⟨ha, hf⟩
  obtain ⟨hl, hr⟩ := T_102217 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff R P_155).mp ha, hf⟩
  exact ⟨P_106.well_defined (RingEquiv.opOp R).symm hr, hl⟩

end DartLean
