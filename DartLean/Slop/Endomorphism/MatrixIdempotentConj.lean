module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Idempotent matrices over a field are conjugate to `diag(1, …, 1, 0, …, 0)`

An idempotent `A ∈ M_n(K)` is the projection of `Kⁿ` onto `range A` along `ker A`.  A basis adapted
to `Kⁿ = range A ⊕ ker A` diagonalizes it, so `A = P · D_r · P⁻¹` with `D_r` the diagonal `0/1`
matrix carrying `r = rank A` leading ones.

* `idemDiag e r`: the diagonal matrix with entry `1` at `i` iff `e i < r`, for an enumeration
  `e : ι ≃ Fin m` of the index type.
* `matrix_isIdempotentElem_iff_exists_conj_idemDiag`: `A` is idempotent iff
  `A = P * idemDiag e r * P⁻¹` for a unit `P` and some `r ≤ m`.
-/

@[expose] public section

namespace DartLean

open Matrix Module

/-- The diagonal `0/1` matrix whose `1`s sit at the indices `i` with `e i < r` (the first `r`
indices in the enumeration `e`). -/
noncomputable def idemDiag {ι K : Type*} [DecidableEq ι] [Zero K] [One K] {m : ℕ} (e : ι ≃ Fin m)
    (r : ℕ) : Matrix ι ι K :=
  Matrix.diagonal fun i => if (e i : ℕ) < r then 1 else 0

theorem isIdempotentElem_idemDiag {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K] {m : ℕ}
    (e : ι ≃ Fin m) (r : ℕ) : IsIdempotentElem (idemDiag (K := K) e r) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

/-- **Idempotent matrices over a field are diagonalizable**: `A ∈ M_ι(K)` is idempotent iff it is
conjugate to the standard diagonal idempotent `idemDiag e r` (with `r = rank A` leading ones). -/
theorem matrix_isIdempotentElem_iff_exists_conj_idemDiag {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {m : ℕ} (e : ι ≃ Fin m) (A : Matrix ι ι K) :
    IsIdempotentElem A ↔
      ∃ (P : (Matrix ι ι K)ˣ) (r : ℕ), r ≤ m ∧
        A = (P : Matrix ι ι K) * idemDiag e r * (↑P⁻¹ : Matrix ι ι K) := by
  constructor
  · intro hA
    set f := Matrix.toLin' A with hf
    have hfI : IsIdempotentElem f := by
      change f ∘ₗ f = f
      simp only [hf, Matrix.toLin'_apply']
      rw [← Matrix.mulVecLin_mul, hA.eq]
    have hc := LinearMap.IsIdempotentElem.isCompl hfI
    set p := LinearMap.range f
    set q := LinearMap.ker f
    set r := finrank K p
    set s := finrank K q
    let b0 : Basis (Fin r ⊕ Fin s) K (ι → K) :=
      ((Module.finBasis K p).prod (Module.finBasis K q)).map
        (Submodule.prodEquivOfIsCompl p q hc)
    have hrs : r + s = m := by
      have h1 := Module.finrank_eq_card_basis b0
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_congr e, Fintype.card_fin] at h1
      exact h1.symm
    let σ : (Fin r ⊕ Fin s) ≃ ι := (finSumFinEquiv.trans (finCongr hrs)).trans e.symm
    let b : Basis ι K (ι → K) := b0.reindex σ
    -- `f` fixes the first `r` basis vectors and kills the rest
    have hb0 : ∀ x : Fin r ⊕ Fin s,
        f (b0 x) = if ((finSumFinEquiv x : Fin (r + s)) : ℕ) < r then b0 x else 0 := by
      rintro (i | j)
      · have hmem : b0 (Sum.inl i) ∈ p := by
          simp [b0, Submodule.coe_prodEquivOfIsCompl']
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.is_lt, ↓reduceIte]
        exact (LinearMap.IsIdempotentElem.mem_range_iff hfI).mp hmem
      · have hmem : b0 (Sum.inr j) ∈ q := by
          simp [b0, Submodule.coe_prodEquivOfIsCompl']
        have hnot : ¬ (r + (j : ℕ) < r) := by omega
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, hnot, ↓reduceIte]
        exact hmem
    have hb : ∀ i : ι, f (b i) = if (e i : ℕ) < r then b i else 0 := by
      intro i
      obtain ⟨x, rfl⟩ := σ.surjective i
      have h := hb0 x
      simp only [b, Basis.reindex_apply, Equiv.symm_apply_apply]
      simpa [σ] using h
    have hD : LinearMap.toMatrix b b f = idemDiag e r := by
      ext i j
      rw [LinearMap.toMatrix_apply, hb, idemDiag, Matrix.diagonal_apply]
      rcases eq_or_ne i j with rfl | hij
      · split_ifs <;> simp_all
      · split_ifs <;> simp [hij.symm]
    let std := Pi.basisFun K ι
    let P : (Matrix ι ι K)ˣ :=
      ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b,
        b.toMatrix_mul_toMatrix_flip std⟩
    refine ⟨P, r, by omega, ?_⟩
    have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix std b std b f
    rw [hD, LinearMap.toMatrix_eq_toMatrix', hf, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] at key
    exact key.symm
  · rintro ⟨P, r, -, rfl⟩
    change _ * _ = _
    have hD := (isIdempotentElem_idemDiag (K := K) e r).eq
    calc (P : Matrix ι ι K) * idemDiag e r * ↑P⁻¹ * (↑P * idemDiag e r * ↑P⁻¹)
        = ↑P * (idemDiag e r * (↑P⁻¹ * ↑P) * idemDiag e r) * ↑P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ↑P * idemDiag e r * ↑P⁻¹ := by
          rw [Units.inv_mul, Matrix.mul_one, hD]

end DartLean
