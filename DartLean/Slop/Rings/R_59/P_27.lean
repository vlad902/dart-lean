module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_59.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000059` (Malcev's nonembeddable domain) does not have stable range 1

DART's reason: "With `B = 1 - x a`, then `x a + b = 1`, but `a + Y b ∈ ℚ^×` does not have any
solutions for `Y`."  Formalized with the concrete witness `a = 1 + g`, `b = g²`, `x = 1 - g`
where `g = m59 0` is the first monoid generator: `(1-g)(1+g) + g² = 1`.

All three of Malcev's relations `ax = by`, `cx = dy`, `au = bv` are *length-homogeneous* (both
sides are words of length `2`), so the total-degree map is a monoid hom `M ↠ ℕ` and
`ℚ[M] ↠ ℚ[X]` sending every generator to `X`.  Downstream, `1 + X + s X²` has degree-`1`
coefficient `1 ≠ 0`, so it is not a constant, hence not a unit of `ℚ[X]`.

This argument is independent of `R_59_isDomain`. -/

theorem R_59_rel_length (a b : FreeMonoid (Fin 8)) (h : Rel59 a b) :
    FreeMonoid.lift (fun _ : Fin 8 => (X : ℚ[X])) a
      = FreeMonoid.lift (fun _ : Fin 8 => (X : ℚ[X])) b := by
  cases h <;> simp [g59]

/-- The total-degree monoid hom `M_59 →* ℚ[X]`, `every generator ↦ X`. -/
noncomputable def M_59ToPoly : M_59 →* ℚ[X] :=
  PresentedMonoid.lift (rels := Rel59) (fun _ : Fin 8 => (X : ℚ[X])) R_59_rel_length

@[simp] theorem M_59ToPoly_of (i : Fin 8) : M_59ToPoly (m59 i) = X := rfl

/-- The induced surjection `ℚ[M] →+* ℚ[X]`. -/
noncomputable def R_59ToPoly : R_59 →+* ℚ[X] :=
  (MonoidAlgebra.lift ℚ ℚ[X] M_59 M_59ToPoly : MonoidAlgebra ℚ M_59 →ₐ[ℚ] ℚ[X]).toRingHom

/-- The image of the generator `a`. -/
noncomputable def g_59 : R_59 := MonoidAlgebra.single (m59 0) (1 : ℚ)

theorem R_59ToPoly_g : R_59ToPoly g_59 = X := by
  change (MonoidAlgebra.lift ℚ ℚ[X] M_59 M_59ToPoly) (MonoidAlgebra.single (m59 0) (1 : ℚ)) = X
  rw [MonoidAlgebra.lift_single]
  simp

/-- `PROP_000027` (stable range 1) fails for `RING_000059`. -/
@[dart_ring_property]
theorem not_P_27_R_59 : ¬ P_27 R_59 := by
  have key : ∀ s : ℚ[X], ¬ IsUnit (1 + X + s * X ^ 2) := by
    intro s hs
    have hdeg : (1 + X + s * X ^ 2 : ℚ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hs
    have hzero : (1 + X + s * X ^ 2 : ℚ[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    norm_num at hzero
  refine StableRangeRefute.not_isStableRange1_of_hom R_59ToPoly
    (1 + g_59) (g_59 ^ 2) (1 - g_59) (by noncomm_ring) ?_
  intro s
  rw [map_add, map_one, map_pow, R_59ToPoly_g]
  exact key s

end DartLean
