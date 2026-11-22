module

public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.Rings.R_190.Dimension
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.MatrixGlobalDim

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-- **DART's `DIM_000005` for `RING_000191`: `∞`** (`MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top`,
`R_190_weakGlobalDim_eq`). -/
@[dart_ring_fact]
theorem R_191_weakGlobalDim_eq (prm : R_191.Param) : weakGlobalDim (R_191 prm) = ⊤ :=
  MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top (ι := Fin 2) (R_190_weakGlobalDim_eq prm)

section
/-- **Classical Krull dimension of `RING_000191 = M₂(R_190)`: `∞`**, since
`dim Mₙ(R) = dim R` (`ringClassicalKrullDim_matrix`) and `dim R_190 = ∞`
(`R_190_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_191_krullDim_eq (prm : R_191.Param) : ringClassicalKrullDim (R_191 prm) = ⊤ := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) (R_190 prm)) = ⊤
  rw [ringClassicalKrullDim_matrix, R_190_krullDim_eq]
end

end DartLean
