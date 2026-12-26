module

public import DartLean.Slop.Rings.R_100365.Def
public import DartLean.Slop.Rings.R_100365.DubrovinChain.Properties
public import DartLean.Slop.RingTheorems.T_96

@[expose] public section

/-! # `R_100365`: ring-property facts

`T = R_100365 prm` is local (hence semiperfect), right FPF, right Kasch, has essential right socle,
and is not right self-injective, hence not right PF. Each fact is the left-handed fact about
`A = Tᵒᵖ` from `DartLean/Slop/Rings/R_100365/DubrovinChain/Properties.lean`. -/

namespace DartLean

universe u

variable (prm : R_100365.Param.{u})

/-- **R_100365 is local** (`P_23`). -/
theorem P_23_R_100365 : P_23 (R_100365 prm) :=
  P_23.symmetric (R_100365.Data.isLocalRing (R_100365.data prm.K))

/-- **R_100365 is semiperfect** (`P_25`): it is local. -/
theorem P_25_R_100365 : P_25 (R_100365 prm) := T_96 (P_23_R_100365 prm)

/-- **R_100365 is right FPF** (`P_79`, right). -/
theorem P_79_right_R_100365 : P_79.right (R_100365 prm) :=
  RingProperty.right_op_of_left _ (R_100365.data prm.K).P_79_left

/-- **R_100365 is right Kasch** (`P_81`, right). -/
theorem P_81_right_R_100365 : P_81.right (R_100365 prm) :=
  RingProperty.right_op_of_left _ (R_100365.data prm.K).P_81_left

/-- **R_100365 has essential right socle** (`P_101`, right). -/
theorem P_101_right_R_100365 : P_101.right (R_100365 prm) :=
  RingProperty.right_op_of_left _ (R_100365.data prm.K).P_101_left

/-- **R_100365 is not right self-injective** (`P_80`, right). -/
theorem not_P_80_right_R_100365 : ¬ P_80.right (R_100365 prm) := fun h =>
  (R_100365.data prm.K).not_P_80_left ((RingProperty.left_iff_right_op _).mpr h)

/-- **R_100365 is not right PF** (`P_78`, right). -/
theorem not_P_78_right_R_100365 : ¬ P_78.right (R_100365 prm) := fun h =>
  not_P_80_right_R_100365 prm h.1

end DartLean
