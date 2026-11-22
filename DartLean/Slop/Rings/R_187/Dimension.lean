module

public import DartLean.Slop.Rings.R_187.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_186.Dimension
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.Dimension.MatrixGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-- **`#R_187 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since `R_186` is. -/
@[dart_ring_fact]
theorem R_187_card_eq : Cardinal.mk R_187 = Cardinal.aleph0 := by
  have : Countable R_187 := P_149_R_187
  have : Infinite R_186 := by
    have : CharZero R_186 := charZero_of_ratHom
      ((algebraMap R_186.Core.Base R_186).comp (algebraMap ℚ R_186.Core.Base))
    infer_instance
  have : Infinite R_187 :=
    Infinite.of_injective
      (fun r : R_186 => (Matrix.diagonal fun _ => r : Matrix (Fin 2) (Fin 2) R_186))
      (Matrix.diagonal_injective.comp Function.const_injective)
  exact Cardinal.mk_eq_aleph0 R_187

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

/-- **DART's `DIM_000004` (left) for `RING_000187`: `3`.**  Global dimension is a Morita
invariant (`globalDimension_matrix`), and `gl.dim R_186 = 3`. -/
@[dart_ring_fact]
theorem R_187_globalDimension_eq : globalDimension.{0} R_187 = 3 := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) R_186) = 3
  rw [globalDimension_matrix]
  exact R_186_globalDimension_eq_three.1

/-- **DART's `DIM_000004` (right) for `RING_000187`: `3`** (`globalDimension_matrix_op`). -/
@[dart_ring_fact]
theorem R_187_globalDimension_op_eq : globalDimension.{0} R_187ᵐᵒᵖ = 3 := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) R_186)ᵐᵒᵖ = 3
  rw [globalDimension_matrix_op]
  exact R_186_globalDimension_eq_three.2

/-- **DART's `DIM_000005` for `RING_000187`: `3`.**  `R_186` is Noetherian, so the weak global
dimension of `M₂(R_186)` is `gl.dim R_186` (`weakGlobalDim_matrix_of_isNoetherianRing`). -/
@[dart_ring_fact]
theorem R_187_weakGlobalDim_eq : weakGlobalDim R_187 = 3 := by
  change weakGlobalDim (Matrix (Fin 2) (Fin 2) R_186) = 3
  rw [weakGlobalDim_matrix_of_isNoetherianRing]
  exact R_186_globalDimension_eq_three.1

section
/-- **DART's `DIM_000006` for `RING_000187`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_187_udim_eq : udim R_187 R_187 = 2 :=
  UDC.udim_matrix_of_isDomain (n := Fin 2) (R := R_186)
end

section
/-- **DART's `DIM_000006` for `RING_000187`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_187_udim_op_eq : udim R_187ᵐᵒᵖ R_187ᵐᵒᵖ = 2 :=
  UDC.udim_op_matrix_of_isDomain (n := Fin 2) (R := R_186)
end

end DartLean
