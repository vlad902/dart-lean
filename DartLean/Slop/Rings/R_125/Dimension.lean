module

public import DartLean.Slop.Rings.R_125.P_71
public import DartLean.Slop.Rings.R_125.Localization
public import DartLean.Slop.Rings.R_125.RoughGlobalDimension
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.OreExtension.WeylRankOneGlobalDimension

@[expose] public section

/-! # Global and weak global dimension of the second Weyl algebra

McConnell–Robson, *Noncommutative Noetherian Rings*, Theorem 7.5.8(iii).
A localization in one generator of the second Weyl pair is a differential
polynomial ring over the first Weyl algebra with rational-function coefficients.
Localization in the other generator gives the same bound by the Fourier
automorphism. These two localizations jointly detect torsion, so the bound
descends to the second Weyl algebra.
-/

namespace DartLean

namespace R_125

/-- Non-semiheredity already rules out right global dimension at most one. -/
theorem not_right_globalDimension_le_one : ¬ globalDimension.{0} R_125ᵐᵒᵖ ≤ 1 := by
  intro h
  exact not_P_71_right_R_125 fun I _ =>
    (globalDimension_le_one_iff R_125ᵐᵒᵖ).mp h I

/-- Each of the two Weyl charts has global dimension at most two. -/
theorem localized_globalDimension_le_two : globalDimension.{0} Localized ≤ 2 := by
  let : IsNoetherianRing (WeylK.A1 (RatFunc ℚ)) := DiffPoly.isNoetherianRing
  let : IsNoetherianRing Localized := DiffPoly.isNoetherianRing
  have h : globalDimension.{0} (WeylK.A1 (RatFunc ℚ))ᵐᵒᵖ ≤ 1 := by
    obtain ⟨s⟩ := DiffPoly.P_163 (WeylK.dq (RatFunc ℚ))
    let := s
    rw [← globalDimension_eq_of_ringEquiv (starRingEquiv (R := WeylK.A1 (RatFunc ℚ)))]
    exact WeylK.globalDimension_A1_le_one (RatFunc ℚ)
  exact (globalDimension_le_globalDimension_op Localized).trans
    (DiffPoly.globalDimension_op_le localizedDerivative 1 h)

/-- The upper bound descends from the two charts of the second Weyl pair. -/
theorem globalDimension_le_two : globalDimension.{0} R_125 ≤ 2 := by
  let : IsNoetherianRing R_125 := leftNoetherian
  exact globalDimension_le_of_ore_charts 2 xChart dChart globalDimension_le_three
    localized_globalDimension_le_two localized_globalDimension_le_two
    rightFractions_xChart rightFractions_dChart denominator_joint_detection

theorem right_globalDimension_le_two : globalDimension.{0} R_125ᵐᵒᵖ ≤ 2 := by
  obtain ⟨s⟩ := P_163_R_125
  let := s
  rw [← globalDimension_eq_of_ringEquiv (starRingEquiv (R := R_125))]
  exact globalDimension_le_two

end R_125

/-- `DIM_000004` for `RING_000125`, on the right. -/
@[dart_ring_fact]
theorem R_125_globalDimension_op_eq : globalDimension.{0} R_125ᵐᵒᵖ = 2 :=
  le_antisymm R_125.right_globalDimension_le_two
    (two_le_of_not_le_one R_125.not_right_globalDimension_le_one)

/-- `DIM_000004` for `RING_000125`, on the left. -/
@[dart_ring_fact]
theorem R_125_globalDimension_eq : globalDimension.{0} R_125 = 2 := by
  obtain ⟨s⟩ := P_163_R_125
  let := s
  rw [globalDimension_eq_of_ringEquiv (starRingEquiv (R := R_125)), R_125_globalDimension_op_eq]

/-- `DIM_000005` for `RING_000125`. -/
@[dart_ring_fact]
theorem R_125_weakGlobalDim_eq : weakGlobalDim R_125 = 2 := by
  let : IsNoetherianRing R_125 := R_125.leftNoetherian
  rw [← globalDimension_eq_weakGlobalDim, R_125_globalDimension_eq]

end DartLean
