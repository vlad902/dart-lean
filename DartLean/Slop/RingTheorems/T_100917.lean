module

public import DartLean.Slop.Divisibility.BezoutOreHelpers
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100917` — sr1 ∧ fud (L) ∧ left Bezout ∧ right Ore ⟹ left Ore

**Citation.**  None: this project's own argument (DaRT's publications and the held texts on Ore
and Bezout rings were searched).

**Proof.**  `BezoutOre.P_94_left_of_sb`: under stable range 1, finite left uniform
dimension and left Bezout, it suffices that `r(y) = 0` whenever `d` and `y d` are regular.  If
`y w = 0`, the right Ore condition at `(d, w)` gives a regular `d'` and some `w'` with
`w d' = d w'`.  Then `(y d) w' = y w d' = 0`, so `w' = 0`, so `w d' = 0`, so `w = 0`
(`BezoutOre.H_of_P_94_right`).

Special case: semilocal ∧ left Bezout ∧ right Ore ⟹ left Ore (semilocal ⟹ sr1, `T_99`; semilocal
∧ left Bezout ⟹ fud (L), `T_100720`).
-/

variable {R : Type u} [Ring R]

/-- **T_100917** (`LOG.yaml`, DaRT side codes `0:27 ∧ 2:85 ∧ 2:67 ∧ 3:94 ⟹ 2:94`). -/
@[dart_ring_theorem]
theorem T_100917 : P_27 R ∧ P_85.left R ∧ P_67.left R ∧ P_94.right R → P_94.left R := by
  rintro ⟨h27, h85l, h67, h94r⟩
  have : IsBezout R := h67
  exact BezoutOre.P_94_left_of_sb h27 h85l (BezoutOre.H_of_P_94_right h94r)

/-- The mirror of `T_100917`. -/
theorem T_100917_right : P_27 R ∧ P_85.right R ∧ P_67.right R ∧ P_94.left R → P_94.right R :=
  fun ⟨h27, h85r, h67, h94l⟩ => T_100917 (R := Rᵐᵒᵖ)
    ⟨P_27.symmetric h27, h85r, h67, (RingProperty.left_iff_right_op R).mp h94l⟩

end DartLean
