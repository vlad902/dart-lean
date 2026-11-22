module

public import DartLean.Slop.Completion.LinearCompactDual
public import DartLean.Slop.QuasiFrobenius.OsofskyPF
public import DartLean.Slop.RingTheorems.T_100145

@[expose] public section

universe u

namespace DartLean

/-! # `T_100082` — a cogenerator ring is linearly compact

**Citation** (`T_100082/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999),
Theorem (19.69), p. 530 (Onodera): `R` is a cogenerator ring (`R_R` and `_R R` cogenerators) iff
`R_R` is a linearly compact cogenerator; the proof runs through (19.66).

**Generalization over the entry.**  T_100082 is *cogenerator (both sides) ⟹ linearly compact (both
sides)*.  The theorem `T_100082` proves the stronger one-sided rule
*dual (left) ∧ self-injective (right) ⟹ linearly compact (left)* (and its mirror): Onodera's
argument only uses `l(r(L)) = L` for left ideals and right self-injectivity
(`LinearCompactDual.P_170_left_of_P_91_left_of_P_80_right`).  T_100082 itself follows because a
cogenerator ring is dual (`T_100145`) and self-injective on both sides (Kasch + Osofsky,
`OsofskyPF.injective_of_p102_of_p81_right`); see `T_100082_cogenerator`. -/

variable {R : Type u} [Ring R]

/-- **`T_100082`** (generalized T_100082): left dual `∧` right self-injective `⟹` left linearly
compact, and the mirror. -/
@[dart_ring_theorem]
theorem T_100082 : P_91.right R ∧ P_80.left R → P_170.right R :=
  fun h => LinearCompactDual.P_170_left_of_P_91_left_of_P_80_right (R := Rᵐᵒᵖ) h.1
    (RingProperty.right_op_of_left R h.2)

/-- **T_100082 as stated**: a cogenerator ring (both sides) is linearly compact on both sides. -/
theorem T_100082_cogenerator (hl : P_102.{u}.left R) (hr : P_102.{u}.right R) :
    P_170.left R ∧ P_170.right R := by
  -- self-injective on both sides (Kasch + Osofsky)
  have h80l : P_80.left R :=
    injective_of_p102_of_p81_right hl (p81_left_of_p102 hr)
  have h80r : P_80.right R :=
    injective_of_p102_of_p81_right (R := Rᵐᵒᵖ) hr (RingProperty.right_op_of_left _ (p81_left_of_p102 hl))
  exact ⟨LinearCompactDual.P_170_left_of_P_91_left_of_P_80_right (DartLean.T_100145 hl) h80r,
    T_100082 ⟨DartLean.T_100145 (R := Rᵐᵒᵖ) hr, h80l⟩⟩

end DartLean
