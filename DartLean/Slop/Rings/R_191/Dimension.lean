module

public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.Rings.R_190.Dimension
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.MatrixGlobalDim

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-- **`#R_191 = ℵ₀`** (DART `DIM_000003`): `M₂(R_190)` with `R_190` countable and of characteristic zero. -/
@[dart_ring_fact]
theorem R_191_card_eq (prm : R_191.Param) : Cardinal.mk (R_191 prm) = Cardinal.aleph0 := by
  have : Countable (R_190 prm) := P_149_R_190 prm
  have : Countable (R_191 prm) := inferInstanceAs (Countable (Fin 2 → Fin 2 → (R_190 prm)))
  have : Infinite (R_190 prm) := by
    have : CharZero (R_190 prm) := RingHom.charZero (augQ_190 prm)
    infer_instance
  have : Infinite (R_191 prm) :=
    Infinite.of_injective
      (fun r : (R_190 prm) => (Matrix.diagonal fun _ => r : Matrix (Fin 2) (Fin 2) (R_190 prm)))
      (Matrix.diagonal_injective.comp Function.const_injective)
  exact Cardinal.mk_eq_aleph0 (R_191 prm)

/-- **DART's `DIM_000004` (left) for `RING_000191`: `∞`** (`globalDimension_matrix`,
`R_190_globalDimension_eq`). -/
@[dart_ring_fact]
theorem R_191_globalDimension_eq (prm : R_191.Param) : globalDimension.{0} (R_191 prm) = ⊤ := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) (R_190 prm)) = ⊤
  rw [globalDimension_matrix, R_190_globalDimension_eq]

/-- **DART's `DIM_000004` (right) for `RING_000191`: `∞`** (`globalDimension_matrix_op`). -/
@[dart_ring_fact]
theorem R_191_globalDimension_op_eq (prm : R_191.Param) : globalDimension.{0} (R_191 prm)ᵐᵒᵖ = ⊤ := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) (R_190 prm))ᵐᵒᵖ = ⊤
  rw [globalDimension_matrix_op, R_190_globalDimension_op_eq]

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
