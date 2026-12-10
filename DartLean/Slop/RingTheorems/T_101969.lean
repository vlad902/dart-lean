module

public import DartLean.Slop.FPF.ArmendarizSimpleInjective

@[expose] public section

/-! # Armendariz left FPF rings are right mininjective -/

namespace DartLean

/-- An Armendariz left FPF ring is right mininjective. -/
theorem T_101969 {R : Type*} [Ring R] (ha : P_155 R) (hf : P_79.left R) :
    P_179.right R :=
  ArmendarizFPF.right_mininjective ha hf

end DartLean
