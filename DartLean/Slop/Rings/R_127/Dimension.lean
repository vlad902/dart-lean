module

public import DartLean.Slop.Rings.R_127.P_134
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

universe u

open R_127.P134

/-- **Krull dimension of `RING_000127` is `2`.**  `R` is an injective finite extension of the
regular local ring `S` of dimension `2`; `dim R ≤ 2` is `R_127.P134.ringKrullDim_le_two`, and
`dim R = dim S ≥ 2` by going-up. -/
@[dart_ring_fact]
theorem R_127_krullDim_eq (prm : R_127.Param.{u}) : ringClassicalKrullDim (R_127 prm) = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm (R_127.P134.ringKrullDim_le_two prm) ?_
  let := algS prm
  have hmon := R_127.Core.quad_monic (zS_127 prm)
  have : Module.Finite (S_127 prm) (R_127 prm) := hmon.finite_adjoinRoot
  have : Algebra.IsIntegral (S_127 prm) (R_127 prm) := inferInstance
  have : FaithfulSMul (S_127 prm) (R_127 prm) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact AdjoinRoot.of.injective_of_degree_ne_zero (by
      change (Polynomial.X ^ 2 - Polynomial.C (zS_127 prm)).degree ≠ 0
      rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := S_127 prm) (S := R_127 prm)]
  exact R_127.two_le_ringKrullDim prm

/-- **`#R_127 = ℵ₀`** (DART `DIM_000003`): for every parameter, countable, and infinite since `ringKrullDim = 2 ≠ 0`. -/
@[dart_ring_fact]
theorem R_127_card_eq (prm : R_127.Param.{u}) : Cardinal.mk (R_127 prm) = Cardinal.aleph0 := by
  have : Countable (R_127 prm) := P_149_R_127 prm
  have : Infinite (R_127 prm) := infinite_of_ringKrullDim_ne_zero (by
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_127_krullDim_eq _))]; norm_num)
  exact Cardinal.mk_eq_aleph0 _

end DartLean
