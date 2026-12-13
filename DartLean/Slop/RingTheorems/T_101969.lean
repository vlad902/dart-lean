module

public import DartLean.Slop.FPF.ArmendarizSimpleInjective

@[expose] public section

/-! # Armendariz left FPF rings are right mininjective -/

namespace DartLean

/-- An Armendariz left FPF ring is right mininjective. -/
@[dart_ring_theorem]
theorem T_101969 {R : Type*} [Ring R] : P_155 R ∧ P_79.left R → P_179.right R :=
  fun ⟨ha, hf⟩ => ArmendarizFPF.right_mininjective ha hf

end DartLean
