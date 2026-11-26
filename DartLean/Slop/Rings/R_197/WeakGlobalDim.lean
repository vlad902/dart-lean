module

public import DartLean.Slop.Rings.R_196.WeakGlobalDim
public import DartLean.Slop.Rings.R_197.Def
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim

@[expose] public section

/-! # `RING_000197` has infinite weak global dimension (`DIM_000005`)

`R_197 = M₂(R_196)` and `w.gl.dim R_196 = ∞` (`R_196_weakGlobalDim_eq`); the weak global
dimension of a matrix ring is at least that of the base (`weakGlobalDim_matrix_eq_top`). -/

namespace DartLean

/-- **DART's `DIM_000005` for `RING_000197`: `∞`.** -/
@[dart_ring_fact]
theorem R_197_weakGlobalDim_eq (prm : R_197.Param.{u}) : weakGlobalDim (R_197 prm) = ⊤ :=
  MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top (ι := Fin 2) (R_196_weakGlobalDim_eq prm)

/-- **DART's `DIM_000004` (left) for `RING_000197`: `∞`.** -/
@[dart_ring_fact]
theorem R_197_globalDimension_eq (prm : R_197.Param.{u}) :
    globalDimension.{u} (R_197 prm) = ⊤ :=
  top_le_iff.mp ((R_197_weakGlobalDim_eq prm).symm.le.trans (weakGlobalDim_le_globalDimension _))

/-- **DART's `DIM_000004` (right) for `RING_000197`: `∞`.** -/
@[dart_ring_fact]
theorem R_197_globalDimension_op_eq (prm : R_197.Param.{u}) :
    globalDimension.{u} (R_197 prm)ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp ((R_197_weakGlobalDim_eq prm).symm.le.trans
    (weakGlobalDim_le_globalDimension_op _))

end DartLean
