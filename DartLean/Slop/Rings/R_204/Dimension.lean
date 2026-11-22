module

public import DartLean.Slop.Rings.R_204.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_169.Dimension
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.MatrixGlobalDim

@[expose] public section

namespace DartLean

/-- **`#R_204 = ℵ₀`** (DART `DIM_000003`): `M₂(R_169)` with `R_169` countable and infinite (it is not Noetherian). -/
@[dart_ring_fact]
theorem R_204_card_eq : Cardinal.mk R_204 = Cardinal.aleph0 := by
  have : Countable R_204 := inferInstance
  have : Infinite R_169 := infinite_of_not_isNoetherianRing not_P_64_left_R_169
  have : Infinite R_204 :=
    Infinite.of_injective
      (fun r : R_169 => (Matrix.diagonal fun _ => r : Matrix (Fin 2) (Fin 2) R_169))
      (Matrix.diagonal_injective.comp Function.const_injective)
  exact Cardinal.mk_eq_aleph0 R_204

/-- **DART's `DIM_000001` for `RING_000204`: `∞`.**  `M₂(R_169)` has the classical Krull
dimension of `R_169` (`ringClassicalKrullDim_matrix`). -/
@[dart_ring_fact]
theorem R_204_krullDim_eq : ringClassicalKrullDim R_204 = ⊤ := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) R_169) = ⊤
  rw [ringClassicalKrullDim_matrix, ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_169_krullDim_eq)]

/-- **DART's `DIM_000004` (left) for `RING_000204`: `∞`.**  Global dimension is Morita invariant
(`globalDimension_matrix`) and `gl.dim R_169 = ∞` (`R_169_globalDimension_eq`). -/
@[dart_ring_fact]
theorem R_204_globalDimension_eq : globalDimension.{0} R_204 = ⊤ := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) R_169) = ⊤
  rw [globalDimension_matrix, R_169_globalDimension_eq]

/-- **DART's `DIM_000004` (right) for `RING_000204`: `∞`** (`globalDimension_matrix_op`). -/
@[dart_ring_fact]
theorem R_204_globalDimension_op_eq : globalDimension.{0} R_204ᵐᵒᵖ = ⊤ := by
  change globalDimension.{0} (Matrix (Fin 2) (Fin 2) R_169)ᵐᵒᵖ = ⊤
  rw [globalDimension_matrix_op, R_169_globalDimension_op_eq]

/-- **DART's `DIM_000005` for `RING_000204`: `∞`.**  `w.gl.dim R ≤ w.gl.dim Mₙ(R)`
(`MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top`, flatness through `M ↦ E₁₁ M`) and
`w.gl.dim R_169 = ∞` (`R_169_weakGlobalDim_eq`). -/
@[dart_ring_fact]
theorem R_204_weakGlobalDim_eq : weakGlobalDim R_204 = ⊤ :=
  MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top (ι := Fin 2) R_169_weakGlobalDim_eq

section
/-- **DART's `DIM_000006` for `RING_000204`**, left: uniform dimension `4`. -/
@[dart_ring_fact]
theorem R_204_udim_eq : udim R_204 R_204 = 4 := by
  obtain ⟨E, hE, hess⟩ := R_169_exists_isUniformSum
  exact UDC.udim_matrix_of_isUniformSum (n := Fin 2) hE hess
end

section
/-- **DART's `DIM_000006` for `RING_000204`**, right: uniform dimension `4`. -/
@[dart_ring_fact]
theorem R_204_udim_op_eq : udim R_204ᵐᵒᵖ R_204ᵐᵒᵖ = 4 :=
  (UDC.udim_op_matrix_eq_of_comm (n := Fin 2) (R := R_169)).trans R_204_udim_eq
end

end DartLean
