module

public import DartLean.Slop.RingTheorems.T_101287

@[expose] public section

/-! # Left Bézout rings of finite left uniform dimension with right Ore are left Ore

Right Ore gives the regularity condition used by `BezoutOre.P_94_left_of_saturation`.
If `d` and `y * d` are regular and `y * w = 0`, right Ore gives
`w * d' = d * w'` with `d'` regular. Multiplying by `y` gives `w' = 0`,
then regularity of `d'` gives `w = 0`. This direct proof removes the stable range one
hypothesis from `T_100917`.
-/

namespace DartLean

/-- Right Ore implies left Ore for left Bézout rings of finite left uniform dimension. -/
@[dart_ring_theorem]
theorem T_101288 {R : Type*} [Ring R] :
    P_67.left R ∧ P_85.left R ∧ P_94.right R → P_94.left R := by
  rintro ⟨hb, hdim, hore⟩
  have : IsBezout R := hb
  exact BezoutOre.P_94_left_of_saturation hdim (BezoutOre.H_of_P_94_right hore)

/-- Left Ore implies right Ore for right Bézout rings of finite right uniform dimension. -/
theorem T_101288_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_85.right R ∧ P_94.left R → P_94.right R :=
  fun ⟨hb, hdim, hore⟩ => T_101288 (R := Rᵐᵒᵖ)
    ⟨hb, hdim, (RingProperty.left_iff_right_op R).mp hore⟩

end DartLean
