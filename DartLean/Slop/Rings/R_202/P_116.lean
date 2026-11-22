module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.CommutativeAlgebra.RegularityDerivations
public import DartLean.Slop.Rings.R_202.Def
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000202 = ℝ[x, y, z]/(x² + y² + z² − 1)` is regular (`PROP_000116`, **has**)

The Euler derivation `D = x ∂ₓ + y ∂ᵧ + z ∂_z` satisfies `D f = 2 f + 2`, and `2` is a unit of the
`ℝ`-algebra, so Stacks [07PF] (`isRegularRing_quotient_span_singleton_of_derivation`) applies to
the regular ring `ℝ[x, y, z]`. -/

/-- The Euler derivation `x ∂ₓ + y ∂ᵧ + z ∂_z` of `ℝ[x, y, z]`. -/
noncomputable def eulerDeriv3 :
    Derivation ℝ (MvPolynomial (Fin 3) ℝ) (MvPolynomial (Fin 3) ℝ) :=
  (X 0 : MvPolynomial (Fin 3) ℝ) • (pderiv (R := ℝ) (0 : Fin 3))
    + (X 1 : MvPolynomial (Fin 3) ℝ) • (pderiv (R := ℝ) (1 : Fin 3))
    + (X 2 : MvPolynomial (Fin 3) ℝ) • (pderiv (R := ℝ) (2 : Fin 3))

theorem eulerDeriv3_f_202 : eulerDeriv3 f_202 = 2 * f_202 + 2 := by
  simp [eulerDeriv3, f_202]
  ring

theorem isUnit_eulerDeriv3_f_202 :
    IsUnit ((Ideal.Quotient.mk (Ideal.span {f_202})) (eulerDeriv3 f_202)) := by
  rw [eulerDeriv3_f_202]
  have h0 : (Ideal.Quotient.mk (Ideal.span {f_202})) f_202 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_add, map_mul, h0, mul_zero, zero_add]
  have : ((2 : MvPolynomial (Fin 3) ℝ)) = algebraMap ℝ (MvPolynomial (Fin 3) ℝ) 2 := by
    rw [MvPolynomial.algebraMap_eq, map_ofNat]
  rw [this, ← RingHom.comp_apply]
  exact (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℝ))).map _

/-- **`R_202` is a regular ring** (the real 2-sphere is smooth). -/
instance R_202_isRegularRing : IsRegularRing R_202 :=
  isRegularRing_quotient_span_singleton_of_derivation eulerDeriv3 f_202 isUnit_eulerDeriv3_f_202

/-- `RING_000202` is regular. -/
@[dart_ring_property]
theorem P_116_R_202 : P_116 R_202 := by
  dsimp [P_116]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance⟩

end DartLean
