module

public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv

@[expose] public section

namespace DartLean

universe u

/-! # `Mₙ(k)[x; d] ≅ Mₙ(k[x; d])` for the entrywise derivation

`RingDerivation.matrix d` is `d` applied entrywise on `Mₙ(k)`, and
`DiffPoly.matrixEquiv d : DiffPoly (d.matrix) ≃+* Matrix n n (DiffPoly d)` sends `A xᵐ` to the
matrix with entries `A_{ij} xᵐ` (universal property `DiffPoly.lift`, with `x ↦ diag(x)`). -/

variable {k : Type u} [Ring k] {n : Type} [Fintype n] [DecidableEq n]

/-- The entrywise derivation of `Mₙ(k)`. -/
def RingDerivation.matrix (d : RingDerivation k) : RingDerivation (Matrix n n k) where
  toFun A := A.map d
  map_add' A B := by ext i j; simp
  leibniz' A B := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
    rw [show d (∑ l, A i l * B l j) = ∑ l, d (A i l * B l j) from
      map_sum d.toAddMonoidHom _ _]
    simp [d.leibniz, Finset.sum_add_distrib]

@[simp] theorem RingDerivation.matrix_apply (d : RingDerivation k) (A : Matrix n n k) (i j : n) :
    (d.matrix A : Matrix n n k) i j = d (A i j) := rfl

namespace DiffPoly

variable (d : RingDerivation k)

theorem matrix_hY (A : Matrix n n k) :
    Matrix.diagonal (fun _ => X d) * (C d).mapMatrix A
      = (C d).mapMatrix A * Matrix.diagonal (fun _ => X d) + (C d).mapMatrix (d.matrix A) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, RingDerivation.matrix_apply]
  exact X_mul_C d (A i j)

/-- `Mₙ(k)[x; d] →+* Mₙ(k[x; d])`. -/
noncomputable def matrixHom : DiffPoly (d.matrix (n := n)) →+* Matrix n n (DiffPoly d) :=
  lift (C d).mapMatrix (Matrix.diagonal fun _ => X d) (matrix_hY d)

theorem coeff_matrixHom (f : DiffPoly (d.matrix (n := n))) (i j : n) (m : ℕ) :
    coeff d (matrixHom d f i j) m = coeff _ f m i j := by
  induction f using induction_on' with
  | h0 => rw [map_zero]; rfl
  | hadd f g hf hg =>
    rw [map_add, Matrix.add_apply, coeff_add_eq, hf, hg, coeff_add_eq, Matrix.add_apply]
  | hmon N A =>
    have hL : matrixHom d (C _ A * X _ ^ N) i j = monomial d N (A i j) := by
      rw [map_mul, map_pow, matrixHom, lift_C, lift_X, Matrix.diagonal_pow, Matrix.mul_diagonal,
        Pi.pow_apply, RingHom.mapMatrix_apply, Matrix.map_apply, monomial_eq]
    rw [hL, ← monomial_eq d.matrix N A, coeff_monomial, coeff_monomial]
    split_ifs <;> rfl

theorem matrixHom_injective : Function.Injective (matrixHom d (n := n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ext_coeff fun m => ?_
  ext i j
  rw [← coeff_matrixHom, hf]
  rfl

theorem matrixHom_surjective : Function.Surjective (matrixHom d (n := n)) := by
  intro M
  have hsingle : ∀ (i j : n) (g : DiffPoly d), Matrix.single i j g ∈ (matrixHom d).range := by
    intro i j g
    induction g using induction_on' with
    | h0 => rw [Matrix.single_zero]; exact zero_mem _
    | hadd f g hf hg => rw [Matrix.single_add]; exact add_mem hf hg
    | hmon m a =>
      refine ⟨C _ (Matrix.single i j a) * X _ ^ m, ?_⟩
      ext i' j'
      rw [map_mul, map_pow, matrixHom, lift_C, lift_X, Matrix.diagonal_pow, Matrix.mul_diagonal,
        Pi.pow_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      by_cases h : i = i' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := h
        rw [Matrix.single_apply_same, Matrix.single_apply_same]
      · rw [Matrix.single_apply_of_ne (h := h), Matrix.single_apply_of_ne (h := h), map_zero,
          zero_mul]
  rw [Matrix.matrix_eq_sum_single M]
  exact sum_mem fun i _ => sum_mem fun j _ => hsingle i j (M i j)

/-- **`Mₙ(k)[x; d] ≃+* Mₙ(k[x; d])`** for the entrywise derivation. -/
noncomputable def matrixEquiv : DiffPoly (d.matrix (n := n)) ≃+* Matrix n n (DiffPoly d) :=
  RingEquiv.ofBijective (matrixHom d) ⟨matrixHom_injective d, matrixHom_surjective d⟩

end DiffPoly

end DartLean
