module

public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_186.Dimension
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.Dimension.MatrixGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Rings.R_186.Properties
public import DartLean.Slop.Rings.R_187.Def

@[expose] public section

namespace DartLean

/-- **DART's `DIM_000001` for `RING_000187`: `3`.**  `M₂(R_186)` has the classical Krull
dimension of `R_186` (`ringClassicalKrullDim_matrix`). -/
@[dart_ring_fact]
theorem R_187_krullDim_eq : ringClassicalKrullDim R_187 = 3 := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) R_186) = 3
  rw [ringClassicalKrullDim_matrix, ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_186_krullDim_eq)]

/-- `R_186` is a regular ring of Krull dimension `3`, so both of its global dimensions are `3`
(`T_100053`). -/
theorem R_186_globalDimension_eq_three :
    globalDimension.{0} R_186 = 3 ∧ globalDimension.{0} R_186ᵐᵒᵖ = 3 := by
  have h := T_100053_eq.{0} P_116_R_186
  rw [ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_186_krullDim_eq)] at h
  exact h

/-- **DART's `DIM_000004` (right) for `RING_000187`: `3`** (`globalDimension_matrix_op`). -/
@[dart_ring_fact]
theorem R_187_globalDimension_op_eq : globalDimension.{0} R_187ᵐᵒᵖ = 3 := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) R_186)ᵐᵒᵖ = 3
  rw [globalDimension_matrix_op]
  exact R_186_globalDimension_eq_three.2

section
end

section
/-- **DART's `DIM_000006` for `RING_000187`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_187_udim_op_eq : udim R_187ᵐᵒᵖ R_187ᵐᵒᵖ = 2 :=
  UDC.udim_op_matrix_of_isDomain (n := Fin 2) (R := R_186)
end

end DartLean
