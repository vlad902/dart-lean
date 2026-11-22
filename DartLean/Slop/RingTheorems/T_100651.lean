module

public import DartLean.Slop.FPF.FPFKaschHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100651` — a ring with R/J simple Artinian and nonzero left socle is left Kasch

Classical (every simple left module and every minimal left ideal have annihilator J when R/J is
simple Artinian, so they are isomorphic), but not in the rule base; by-product of T_100644
(`FPFKasch.P_81_left_of_P_30_of_P_100`). -/

variable {R : Type u} [Ring R]

/-- **T_100651** (side codes `0 ∧ 2 ⟹ 2`): *top simple Artinian ∧ nonzero left socle ⟹ left Kasch*. -/
@[dart_ring_theorem]
theorem T_100651 : P_30 R ∧ P_100.left R → P_81.left R := fun ⟨h30, h100⟩ =>
  FPFKasch.P_81_left_of_P_30_of_P_100 h30 h100

end DartLean
