module

public import DartLean.Slop.Divisibility.BezoutOreHelpers
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingTheorems.T_101222

@[expose] public section

universe u

namespace DartLean

/-! # `T_100916` — sr1 ∧ left Bezout ∧ fud (R) ⟹ left Ore

`T_100916/LOG.yaml`: "ring is stable range 1 AND ring is Bezout on the left AND ring is finite
uniform dimension on the right ===> ring is Ore ring on the left".

**Citation.**  None: this project's own argument (DaRT's publications and the held texts on Ore
and Bezout rings were searched).

**Proof.**  Left Bezout ∧ finite right uniform dimension ⟹ finite left uniform dimension
(`T_101222`, mirrored).  `BezoutOre.P_94_left_of_sb`: under stable range 1, finite left uniform
dimension and left Bezout, it suffices that `r(y) = 0` whenever `d` and `y d` are regular.  Since
`r(d) = 0`, `d R ≅ R_R` has full finite right uniform dimension, so `d R` is essential in `R_R`.
If `y w = 0` with `w ≠ 0`, pick `0 ≠ d p = w q`; then `(y d) p = y w q = 0`, so `p = 0`, a
contradiction (`BezoutOre.H_of_P_85_right`).

Special case: semilocal ∧ left Bezout ∧ fud (R) ⟹ left Ore (semilocal ⟹ sr1, `T_99`).
-/

variable {R : Type u} [Ring R]

/-- **T_100916** (`LOG.yaml`, DaRT side codes `0:27 ∧ 2:67 ∧ 3:85 ⟹ 2:94`). -/
@[dart_ring_theorem]
theorem T_100916 : P_27 R ∧ P_67.left R ∧ P_85.right R → P_94.left R := by
  rintro ⟨h27, h67, h85r⟩
  have h85l : P_85.left R := T_101222_right ⟨h67, h85r⟩
  have : IsBezout R := h67
  exact BezoutOre.P_94_left_of_sb h27 h85l (BezoutOre.H_of_P_85_right h85r)

/-- The mirror of `T_100916`. -/
theorem T_100916_right : P_27 R ∧ P_67.right R ∧ P_85.left R → P_94.right R :=
  fun ⟨h27, h67, h85l⟩ => T_100916 (R := Rᵐᵒᵖ)
    ⟨P_27.symmetric h27, h67, (RingProperty.left_iff_right_op R).mp h85l⟩

end DartLean
