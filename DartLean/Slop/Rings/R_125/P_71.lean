module

public import DartLean.Slop.Rings.R_125.Properties
public import DartLean.Slop.Rings.R_28.MatrixNotRickart
public import DartLean.Slop.RingProperties.P_71.Meta
public import DartLean.Slop.RingTheorems.T_59

@[expose] public section

/-! # The second Weyl algebra is not semihereditary

The two commuting generators from different Weyl pairs give a non-split Koszul relation.
The first pair is interchanged by the involution, and the second differential operator
is negated. This converts the obstruction to splitting into a constant-term equation
in the first Weyl algebra.
-/

namespace DartLean

namespace R_125

open DiffPoly

local notation "c" => (Polynomial.C R_66.y : Polynomial R_66)

private theorem y_ne_zero : R_66.y ≠ 0 := by
  intro h
  have := R_66.rel
  rw [h, mul_zero, zero_mul, sub_self] at this
  exact zero_ne_one this

private theorem derivative_C (a : R_66) : derivative (Polynomial.C a) = 0 :=
  Polynomial.derivative_C

/-- The terminal dual Koszul differential misses the unit. -/
theorem C_mul_sub_X_mul_ne_one (u v : DiffPoly derivative) :
    C derivative c * u - X derivative * v ≠ 1 := by
  intro h
  let ψ := starφ derivative polyOp polyOp_derivative
  have hψ := congrArg (fun r => (ψ r).unop) h
  simp only [map_sub, map_mul, map_one, MulOpposite.unop_sub, MulOpposite.unop_mul,
    MulOpposite.unop_one, ψ, starφ_C, starφ_X, polyOp_C, R_66.opHom_y,
    MulOpposite.unop_op, mul_neg, sub_neg_eq_add] at hψ
  refine mul_C_add_mul_X_ne_one (derivative_C R_66.x) (fun a h => ?_)
    ((ψ u).unop) ((ψ v).unop) hψ
  apply R_66.not_mul_x_eq_one (a.coeff 0)
  have hc := congrArg (fun a : Polynomial R_66 => a.coeff 0) h
  rwa [Polynomial.coeff_mul_C, AddMonoidAlgebra.coeff_one_zero] at hc

/-- The two generators used in the Koszul complex commute. -/
theorem X_mul_C_y : X derivative * C derivative c = C derivative c * X derivative := by
  rw [X_mul_C, derivative_C, map_zero, add_zero]

/-- The left Koszul relation between the two generators generates all syzygies. -/
theorem exists_mul_koszul_of_add_eq_zero {r₁ r₂ : DiffPoly derivative}
    (h : r₁ * X derivative + r₂ * C derivative c = 0) :
    ∃ s : DiffPoly derivative, r₁ = -(s * C derivative c) ∧ r₂ = s * X derivative := by
  have hc0 : c ≠ 0 := fun h => y_ne_zero (Polynomial.C_injective (h.trans (map_zero _).symm))
  let : IsDomain R_66 := R_66_isDomain
  obtain ⟨s, hs₂, hs₁⟩ := exists_of_mul_X_add_mul_C_eq_zero hc0 (derivative_C _) h
  exact ⟨s, hs₁, hs₂⟩

/-- The dual Koszul relation generates all right syzygies. -/
theorem exists_koszul_mul_of_sub_eq_zero {u v : DiffPoly derivative}
    (h : C derivative c * u - X derivative * v = 0) :
    ∃ t : DiffPoly derivative, u = X derivative * t ∧ v = C derivative c * t := by
  let ψ := starφ derivative polyOp polyOp_derivative
  have ha (a : R_66) : (ψ (C derivative (Polynomial.C a))).unop =
      C derivative (Polynomial.C (R_66.opHom a).unop) := by
    simp only [ψ, starφ_C, polyOp_C, MulOpposite.unop_op, MulOpposite.unop_op]
  have hx : (ψ (X derivative)).unop = -X derivative := congrArg MulOpposite.unop (starφ_X ..)
  have hy : (ψ (C derivative c)).unop = C derivative (Polynomial.C R_66.x) := by
    rw [ha, R_66.opHom_y, MulOpposite.unop_op]
  have hxx : (ψ (C derivative (Polynomial.C R_66.x))).unop = C derivative c := by
    rw [ha, R_66.opHom_x, MulOpposite.unop_op]
  have hψ := congrArg (fun r => (ψ r).unop) h
  simp only [map_sub, map_mul, map_zero, MulOpposite.unop_sub, MulOpposite.unop_mul,
    MulOpposite.unop_zero, hx, hy, mul_neg, sub_neg_eq_add] at hψ
  let : IsDomain R_66 := R_66_isDomain
  have hx₀ : R_66.x ≠ 0 := by
    intro hz
    have hh := R_66.rel
    rw [hz, zero_mul, mul_zero, sub_self] at hh
    exact zero_ne_one hh
  obtain ⟨s, hs₁, hs₂⟩ := exists_of_mul_X_add_mul_C_eq_zero
    (fun hz => hx₀ (Polynomial.C_injective (hz.trans (map_zero _).symm)))
    (derivative_C R_66.x) (by rwa [add_comm])
  have hinv (a : DiffPoly derivative) : (ψ (ψ a).unop).unop = a :=
    DFunLike.congr_fun (antiHomSq_starφ derivative polyOp polyOp_sq polyOp_derivative) a
  refine ⟨-(ψ s).unop, ?_, ?_⟩
  · have hh := congrArg (fun r => (ψ r).unop) hs₁
    simpa only [hinv, map_mul, MulOpposite.unop_mul, hx, neg_mul, mul_neg] using hh
  · have hh := congrArg (fun r => (ψ r).unop) hs₂
    simpa only [hinv, map_neg, map_mul, MulOpposite.unop_neg, MulOpposite.unop_mul,
      hxx, mul_neg] using hh

private theorem not_matrixRickart :
    ¬ P_72.left (Matrix (Fin 2) (Fin 2) (DiffPoly derivative)) := by
  have : IsDomain R_66 := R_66_isDomain
  have : NoZeroDivisors (DiffPoly derivative) := DiffPoly.noZeroDivisors
  refine not_P_72_left_matrix_of (X derivative) (C derivative c) ?_ X_mul_C_y ?_
    C_mul_sub_X_mul_ne_one
  · intro h
    apply y_ne_zero
    apply Polynomial.C_injective
    exact C_injective _ (h.trans (map_zero _).symm) |>.trans (map_zero _).symm
  · intro r₁ r₂ h
    obtain ⟨s, hs₁, hs₂⟩ := exists_mul_koszul_of_add_eq_zero h
    exact ⟨-s, by rw [hs₁, neg_mul], by rw [hs₂, neg_mul, neg_neg]⟩

end R_125

/-- The second Weyl algebra fails right semiheredity. -/
@[dart_ring_property]
theorem not_P_71_right_R_125 : ¬ P_71.right R_125 := by
  intro h
  obtain ⟨star⟩ := P_163_R_125
  let := star
  have hl : P_71.left R_125 := P_71.well_defined (starRingEquiv (R := R_125)).symm h
  exact R_125.not_matrixRickart (T_59 (MP_2_P_71 2 (by decide) hl))

end DartLean
