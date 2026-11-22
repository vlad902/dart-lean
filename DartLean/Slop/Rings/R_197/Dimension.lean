module

public import DartLean.Slop.Rings.R_196.Dimension
public import DartLean.Slop.Rings.R_197.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.CardinalityTools

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000197` has cardinality `#D`** (`DIM_000003`): `R_197 = M₂(R_196)`, and `R_196` is
infinite of cardinality `#D` (`R_196_card_eq`). -/
@[dart_ring_fact]
theorem R_197_card_eq (prm : R_197.Param.{u}) : Cardinal.mk (R_197 prm) = #prm.D := by
  have := R_196.infinite_D prm
  have : Infinite (R_196 prm) := by
    rw [Cardinal.infinite_iff, R_196_card_eq]; exact aleph0_le_mk _
  change #(Matrix (Fin 2) (Fin 2) (R_196 prm)) = _
  rw [mk_matrix_fin_eq 2 two_ne_zero, R_196_card_eq]

/-- **DART's `DIM_000001` for `RING_000197`: `∞`.**  `dim M₂(S) = dim S`
(`ringClassicalKrullDim_matrix`) and `dim R_196 = ∞` (`R_196_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_197_krullDim_eq (prm : R_197.Param.{u}) :
    ringClassicalKrullDim (R_197 prm) = ⊤ := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) (R_196 prm)) = ⊤
  rw [ringClassicalKrullDim_matrix, R_196_krullDim_eq]

end DartLean
