module

public import DartLean.Slop.Rings.R_202.Def
public import TauCeti.RingTheory.KrullDimension.Integral
public import Mathlib.RingTheory.AdjoinRoot
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

/-- **`#R_202 = 𝔠`** (DART `DIM_000003`): a quotient of `ℝ[x, y, z]` (of cardinality `𝔠`) that
contains `ℝ`. -/
@[dart_ring_fact]
theorem R_202_card_eq : Cardinal.mk R_202 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk R_202 ≤ Cardinal.mk (MvPolynomial (Fin 3) ℝ) :=
          Cardinal.mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := I_202))
      _ ≤ _ := MvPolynomial.cardinalMk_le_max.trans
          (sup_le (sup_le (by rw [Cardinal.mk_real]) ((Cardinal.mk_lt_aleph0 (Fin 3)).le.trans
            Cardinal.aleph0_le_continuum)) Cardinal.aleph0_le_continuum)
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (algebraMap ℝ R_202).injective

/-- `R_202 ≅ ℝ[y, z][x]/(x² + (y² + z² − 1))`, i.e. `AdjoinRoot g_202` over `ℝ[y, z]`. -/
noncomputable def R_202EquivAdjoinRoot : R_202 ≃+* AdjoinRoot g_202 :=
  Ideal.quotientEquiv I_202 (Ideal.span {g_202})
    (MvPolynomial.finSuccEquiv ℝ 2).toRingEquiv (by
      rw [I_202, Ideal.map_span, Set.image_singleton]
      congr 1
      exact (congrArg (fun p => ({p} : Set _)) finSuccEquiv_f_202).symm)

/-- **`ringKrullDim R_202 = 2`** (`DIM_000001`): read in `ℝ[y, z][x]`, the sphere equation is the
monic quadratic `x² + (y² + z² − 1)`, so `R_202` is a free (hence integral and faithful) extension
of `ℝ[y, z]` of rank `2`, and integral extensions preserve Krull dimension
(`TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul`); `dim ℝ[y, z] = 2`. -/
@[dart_ring_fact]
theorem R_202_krullDim_eq : ringClassicalKrullDim R_202 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  rw [ringKrullDim_eq_of_ringEquiv R_202EquivAdjoinRoot]
  have := g_202_monic.finite_adjoinRoot
  have : Algebra.IsIntegral (MvPolynomial (Fin 2) ℝ) (AdjoinRoot g_202) :=
    Algebra.IsIntegral.of_finite _ _
  have := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos g_202_monic (by
    rw [Polynomial.degree_eq_natDegree g_202_monic.ne_zero, g_202_natDegree]
    exact_mod_cast Nat.two_pos)
  rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := MvPolynomial (Fin 2) ℝ),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end DartLean
