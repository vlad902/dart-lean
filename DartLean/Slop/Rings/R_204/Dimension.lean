module

public import DartLean.Slop.Rings.R_204.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_169.Dimension
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.MatrixGlobalDim

@[expose] public section

namespace DartLean

/-- **DART's `DIM_000001` for `RING_000204`: `∞`.**  `M₂(R_169)` has the classical Krull
dimension of `R_169` (`ringClassicalKrullDim_matrix`). -/
@[dart_ring_fact]
theorem R_204_krullDim_eq : ringClassicalKrullDim R_204 = ⊤ := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) R_169) = ⊤
  rw [ringClassicalKrullDim_matrix, ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_169_krullDim_eq)]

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
