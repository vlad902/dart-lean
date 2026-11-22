module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_203.Def
public import DartLean.Slop.Rings.R_202.Dimension
public import DartLean.Slop.Rings.R_202.P_116
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.Dimension.MatrixGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-- **`#R_203 = 𝔠`** (DART `DIM_000003`): `M₃(R_202)`. -/
@[dart_ring_fact]
theorem R_203_card_eq : Cardinal.mk R_203 = Cardinal.continuum := by
  have : Infinite R_202 := Cardinal.infinite_iff.mpr (by rw [R_202_card_eq]; exact Cardinal.aleph0_le_continuum)
  change Cardinal.mk (Matrix (Fin 3) (Fin 3) R_202) = _
  rw [mk_matrix_fin_eq 3 (by norm_num), R_202_card_eq]

/-- **DART's `DIM_000001` for `RING_000203`: `2`.**  `M₃(R_202)` has the classical Krull
dimension of `R_202` (`ringClassicalKrullDim_matrix`). -/
@[dart_ring_fact]
theorem R_203_krullDim_eq : ringClassicalKrullDim R_203 = 2 := by
  change ringClassicalKrullDim (Matrix (Fin 3) (Fin 3) R_202) = 2
  rw [ringClassicalKrullDim_matrix, ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_202_krullDim_eq)]

/-- `R_202` is a regular ring of Krull dimension `2`, so both of its global dimensions are `2`
(`T_100053`). -/
theorem R_202_globalDimension_eq_two :
    globalDimension.{0} R_202 = 2 ∧ globalDimension.{0} R_202ᵐᵒᵖ = 2 := by
  have h := T_100053_eq.{0} P_116_R_202
  rw [ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_202_krullDim_eq)] at h
  exact h

/-- **DART's `DIM_000004` (left) for `RING_000203`: `2`.**  Global dimension is a Morita
invariant (`globalDimension_matrix`), and `gl.dim R_202 = 2`. -/
@[dart_ring_fact]
theorem R_203_globalDimension_eq : globalDimension.{0} R_203 = 2 := by
  change globalDimension.{0} (Matrix (Fin 3) (Fin 3) R_202) = 2
  rw [globalDimension_matrix]
  exact R_202_globalDimension_eq_two.1

/-- **DART's `DIM_000004` (right) for `RING_000203`: `2`** (`globalDimension_matrix_op`). -/
@[dart_ring_fact]
theorem R_203_globalDimension_op_eq : globalDimension.{0} R_203ᵐᵒᵖ = 2 := by
  change globalDimension.{0} (Matrix (Fin 3) (Fin 3) R_202)ᵐᵒᵖ = 2
  rw [globalDimension_matrix_op]
  exact R_202_globalDimension_eq_two.2

/-- **DART's `DIM_000005` for `RING_000203`: `2`.**  `R_202` is Noetherian, so the weak global
dimension of `M₃(R_202)` is `gl.dim R_202` (`weakGlobalDim_matrix_of_isNoetherianRing`). -/
@[dart_ring_fact]
theorem R_203_weakGlobalDim_eq : weakGlobalDim R_203 = 2 := by
  change weakGlobalDim (Matrix (Fin 3) (Fin 3) R_202) = 2
  rw [weakGlobalDim_matrix_of_isNoetherianRing]
  exact R_202_globalDimension_eq_two.1

section
/-- **DART's `DIM_000006` for `RING_000203`**, left: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_203_udim_eq : udim R_203 R_203 = 3 :=
  UDC.udim_matrix_of_isDomain (n := Fin 3) (R := R_202)
end

section
/-- **DART's `DIM_000006` for `RING_000203`**, right: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_203_udim_op_eq : udim R_203ᵐᵒᵖ R_203ᵐᵒᵖ = 3 :=
  UDC.udim_op_matrix_of_isDomain (n := Fin 3) (R := R_202)
end

end DartLean
