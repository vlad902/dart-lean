module

public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import DartLean.Slop.CommutativeAlgebra.NormalLocus
public import DartLean.Slop.Rings.R_91.Def
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import DartLean.Slop.CommutativeAlgebra.RegularityDerivations
public import DartLean.Slop.Dimension.RingKrullDimAux

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

/-! # `RING_000091 = ℝ[x, y]/(x² + y² − 1)` is a Dedekind domain (`PROP_000111`, **has**)

The circle is a *smooth* affine conic, and the Jacobian criterion applies **globally** with a
single derivation, because of the Euler-type identity

  `(x ∂ₓ + y ∂ᵧ)(x² + y² − 1) = 2x² + 2y² = 2·(x² + y² − 1) + 2 ≡ 2  (mod f)`,

and `2` is a unit of the `ℝ`-algebra `R_91`.  (The naive choices `∂ₓ` and `∂ᵧ` do **not** work:
`2x` vanishes at `(0, ±1)` and `2y` at `(±1, 0)`, so neither is a unit mod `f`; the point of the
Euler derivation is that it is nonvanishing on the whole conic at once.)

So `R_91` is a regular ring (`isRegularRing_quotient_span_singleton_of_derivation`, Stacks
[07PF]), hence normal (`IsRegularRing.isNormalRing`, Auslander–Buchsbaum), hence — being a domain
— integrally closed.  Together with Noetherianity and `ringKrullDim R_91 = 1` that is exactly
`IsDedekindDomain`. -/

/-- The Euler derivation `x ∂ₓ + y ∂ᵧ` of `ℝ[x, y]`. -/
noncomputable def eulerDeriv : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) :=
  (X 0 : MvPolynomial (Fin 2) ℝ) • (pderiv (R := ℝ) (0 : Fin 2))
    + (X 1 : MvPolynomial (Fin 2) ℝ) • (pderiv (R := ℝ) (1 : Fin 2))

theorem eulerDeriv_f_91 : eulerDeriv f_91 = 2 * f_91 + 2 := by
  simp [eulerDeriv, f_91]
  ring

theorem isUnit_two_R_91 : IsUnit ((Ideal.Quotient.mk (Ideal.span {f_91})) (eulerDeriv f_91)) := by
  rw [eulerDeriv_f_91]
  have h0 : (Ideal.Quotient.mk (Ideal.span {f_91})) f_91 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_add, map_mul, h0, mul_zero, zero_add]
  have : ((2 : MvPolynomial (Fin 2) ℝ)) = algebraMap ℝ (MvPolynomial (Fin 2) ℝ) 2 := by
    rw [MvPolynomial.algebraMap_eq, map_ofNat]
  rw [this, ← RingHom.comp_apply]
  exact (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℝ))).map _

/-- **`R_91` is a regular ring** (the affine real conic is smooth). -/
instance R_91_isRegularRing : IsRegularRing R_91 :=
  isRegularRing_quotient_span_singleton_of_derivation eulerDeriv f_91 isUnit_two_R_91

instance R_91_isNoetherianRing : IsNoetherianRing R_91 :=
  inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) ℝ ⧸ I_91))

instance R_91_isIntegrallyClosed : IsIntegrallyClosed R_91 :=
  IsNormalRing.isIntegrallyClosed (IsRegularRing.isNormalRing R_91)

/-- `ringKrullDim R_91 ≤ 1`: `ℝ[x, y]` has dimension `2` and `x² + y² − 1` is a nonzerodivisor.
Restated here (rather than derived from `R_91_krullDim_eq` in `Dimension.lean`) because
`Dimension.lean` itself needs `PROP_000070` (`P_70.lean`), which needs the `IsDedekindDomain`
instance built below — importing `Dimension.lean` here would create a cycle. -/
theorem R_91_ringKrullDim_le_one : ringKrullDim R_91 ≤ 1 := by
  refine le_one_of_add_one_le_two ?_
  have hnzd : f_91 ∈ (MvPolynomial (Fin 2) ℝ)⁰ := mem_nonZeroDivisors_of_ne_zero f_91_ne_zero
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  rw [ringKrullDim_mvPolynomial_fin_two_real] at h
  exact h

instance R_91_dimensionLEOne : Ring.DimensionLEOne R_91 where
  maximalOfPrime {p} hp0 hpp :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr R_91_ringKrullDim_le_one) p hp0 hpp

instance R_91_isDedekindDomain : IsDedekindDomain R_91 where

/-- DART records `RING_000091 × PROP_000111` ("Dedekind domain") as **has**. -/
@[dart_ring_property]
theorem P_111_R_91 : P_111 R_91 := ⟨CommMagma.to_isCommutative, inferInstance⟩

end DartLean
