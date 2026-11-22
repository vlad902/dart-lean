module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

/-! # `udim R_199 = 2` on both sides

`ℍ[X]` is uniform on both sides (Shock: `D` uniform ⟹ `D[X]` uniform, for the division rings
`ℍ` and `ℍᵐᵒᵖ`, with `ℍ[X]ᵐᵒᵖ ≅ ℍᵐᵒᵖ[X]`), so `R_199 = M₂(ℍ[X])` is the direct sum of its two
uniform column ideals, and likewise on the right through `M₂(ℍ[X])ᵐᵒᵖ ≅ M₂(ℍ[X]ᵐᵒᵖ)`. -/

namespace DartLean

section

namespace R_199

theorem isUniform_left :
    IsUniformSubmodule (⊤ : Submodule (Polynomial (Quaternion ℝ)) (Polynomial (Quaternion ℝ))) :=
  UDC.isUniform_top_polynomial (UDC.isUniform_top_of_divisionRing _)

theorem isUniform_right :
    IsUniformSubmodule
      (⊤ : Submodule (Polynomial (Quaternion ℝ))ᵐᵒᵖ (Polynomial (Quaternion ℝ))ᵐᵒᵖ) :=
  UDC.isUniform_top_op_polynomial (UDC.isUniform_top_of_divisionRing _)

end R_199

end

/-- **`#R_199 = 𝔠`** (DART `DIM_000003`): `M₂(ℍ[X])` has the cardinality of `ℍ[X]`. -/
@[dart_ring_fact]
theorem R_199_card_eq : Cardinal.mk R_199 = Cardinal.continuum := by
  change Cardinal.mk (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))) = _
  rw [mk_matrix_fin_eq 2 (by norm_num), mk_polynomial_eq_of_infinite, mk_quaternion_real]

/-- **DART's `DIM_000001` for `RING_000199`: `1`.**  `M₂(ℍ[X])` has the classical Krull dimension
of `ℍ[X]` (`ringClassicalKrullDim_matrix`), which is `1`. -/
@[dart_ring_fact]
theorem R_199_krullDim_eq : ringClassicalKrullDim R_199 = 1 := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))) = 1
  rw [ringClassicalKrullDim_matrix]
  exact ringClassicalKrullDim_polynomial_divisionRing ℝ (D := Quaternion ℝ)

section
/-- **DART's `DIM_000006` for `RING_000199`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_199_udim_eq : udim R_199 R_199 = 2 :=
  UDC.udim_matrix_of_isUniform (n := Fin 2) R_199.isUniform_left
end

section
/-- **DART's `DIM_000006` for `RING_000199`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_199_udim_op_eq : udim R_199ᵐᵒᵖ R_199ᵐᵒᵖ = 2 :=
  UDC.udim_op_matrix_of_isUniform (n := Fin 2) R_199.isUniform_right
end

end DartLean
