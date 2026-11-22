module

public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

/-! # 2×2 matrices and 2×2 block matrices

`mul_apply_fin_two`, `isUnit_of_upper_triangular`, and the block transpose
`blockSwap S n : M_n(M₂(S)) ≃+* M₂(M_n(S))`, used to compare a matrix over a 2×2 triangular
extension with its diagonal blocks (e.g. that a derivation-twisted map is full-inverting).
-/

namespace DartLean

theorem mul_apply_fin_two {S : Type*} [Ring S] (M N : Matrix (Fin 2) (Fin 2) S) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- An upper triangular `2 × 2` matrix with unit diagonal entries is a unit. -/
theorem isUnit_of_upper_triangular {S : Type*} [Ring S] (M : Matrix (Fin 2) (Fin 2) S)
    (h10 : M 1 0 = 0) (h0 : IsUnit (M 0 0)) (h1 : IsUnit (M 1 1)) : IsUnit M := by
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have hM : M = !![(u : S), M 0 1; 0, (v : S)] := by
    rw [hu, hv, ← h10]; exact Matrix.eta_fin_two M
  rw [hM]
  generalize M 0 1 = b
  refine ⟨⟨_, !![↑u⁻¹, -(↑u⁻¹ * b * ↑v⁻¹); 0, ↑v⁻¹], ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [← mul_assoc]
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [mul_assoc]

/-- The block transpose `M_n(M₂(S)) ≃ M₂(M_n(S))`. -/
noncomputable def blockSwap (S : Type*) [Ring S] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) S) ≃+*
      Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) S) :=
  ((Matrix.compRingEquiv (Fin n) (Fin 2) S).trans
    (Matrix.reindexRingEquiv S (Equiv.prodComm (Fin n) (Fin 2)))).trans
    (Matrix.compRingEquiv (Fin 2) (Fin n) S).symm

theorem blockSwap_apply {S : Type*} [Ring S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) S)) (i j : Fin 2) (a b : Fin n) :
    blockSwap S n M i j a b = M a b i j := rfl

end DartLean
