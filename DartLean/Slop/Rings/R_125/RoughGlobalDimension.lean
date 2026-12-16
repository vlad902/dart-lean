module

public import DartLean.Slop.Dimension.GlobalDimPID
public import DartLean.Slop.Dimension.PolynomialGlobalDim
public import DartLean.Slop.OreExtension.DifferentialPolynomialRightGlobalDim
public import DartLean.Slop.OreExtension.WeylAlgebraField
public import DartLean.Slop.Rings.R_125.Properties
public import DartLean.Slop.Rings.R_66.P_70
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! # Upper bounds on the global dimensions of Weyl algebras -/

namespace DartLean

open Polynomial

universe u

namespace R_125

theorem globalDimension_op_le_three : globalDimension.{0} R_125ᵐᵒᵖ ≤ 3 := by
  have h₁ : globalDimension.{0} R_66ᵐᵒᵖ ≤ 1 :=
    (globalDimension_le_one_iff _).mpr P_70_right_R_66
  have h₂ : globalDimension.{0} R_66[X]ᵐᵒᵖ ≤ 2 :=
    globalDimension_polynomial_op_le 1 h₁
  exact DiffPoly.globalDimension_op_le derivative 2 h₂

theorem globalDimension_le_three : globalDimension.{0} R_125 ≤ 3 := by
  obtain ⟨s⟩ := P_163_R_125
  let := s
  rw [globalDimension_eq_of_ringEquiv (starRingEquiv (R := R_125))]
  exact globalDimension_op_le_three

end R_125

namespace WeylK

variable (K : Type u) [Field K]

theorem globalDimension_A1_op_le_two : globalDimension.{u} (A1 K)ᵐᵒᵖ ≤ 2 := by
  have h : globalDimension.{u} K[X]ᵐᵒᵖ ≤ 1 := by
    rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite K[X])]
    exact (globalDimension_le_one_iff _).mpr fun I => projective_ideal_of_isPrincipalIdealRing' I
  exact DiffPoly.globalDimension_op_le (dq K) 1 h

theorem globalDimension_A1_le_two : globalDimension.{u} (A1 K) ≤ 2 := by
  obtain ⟨s⟩ := DiffPoly.P_163 (dq K)
  let := s
  rw [globalDimension_eq_of_ringEquiv (starRingEquiv (R := A1 K))]
  exact globalDimension_A1_op_le_two K

end WeylK

end DartLean
