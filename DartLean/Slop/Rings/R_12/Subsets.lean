module

public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Endomorphism.MatrixIdempotentConj
public import DartLean.Slop.Endomorphism.MatrixNilpotentCharpoly
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_12_units_eq (prm : R_12.Param) :
    units (R_12 prm) = {A | Matrix.det (n := Fin prm.n) (R := ℚ) A ≠ 0} := by
  ext A
  change IsUnit (A : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Iff.rfl

@[dart_ring_fact]
theorem R_12_zeroDivisors_eq (prm : R_12.Param) :
    zeroDivisors (R_12 prm) = {A | Matrix.det (n := Fin prm.n) (R := ℚ) A = 0} := by
  have : IsArtinianRing (R_12 prm) := inferInstanceAs (IsArtinianRing (Matrix (Fin prm.n) (Fin prm.n) (ℚ)))
  rw [zeroDivisors_eq_compl_units_of_artinian, R_12_units_eq]
  ext A
  exact not_not

/-- **Nilpotents** of `M_n`: the matrices `A` with characteristic polynomial `X ^ n`. -/
theorem R_12_mem_nilpotents_iff (prm : R_12.Param) (x : R_12 prm) :
    x ∈ nilpotents (R_12 prm) ↔
      (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ)).charpoly = Polynomial.X ^ prm.n := by
  have h := matrix_isNilpotent_iff_charpoly_eq_X_pow
    (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ))
  rw [Fintype.card_fin] at h
  exact h

/-- `nilpotents (R_12 prm)` as a set (`R_12_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_12_nilpotents_eq (prm : R_12.Param) :
    (nilpotents (R_12 prm) : Set (R_12 prm)) =
      {x : R_12 prm | (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ)).charpoly = Polynomial.X ^ prm.n} :=
  Set.ext fun y => R_12_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_n`: the matrices conjugate to a standard diagonal idempotent
`diag(1, …, 1, 0, …, 0)` with `r ≤ n` leading ones (`r` is the rank). -/
theorem R_12_mem_idempotents_iff (prm : R_12.Param) (x : R_12 prm) :
    x ∈ idempotents (R_12 prm) ↔
      ∃ (P : (Matrix (Fin prm.n) (Fin prm.n) (ℚ))ˣ) (r : ℕ), r ≤ prm.n ∧
        (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) =
          (P : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) *
          Matrix.diagonal (fun i : Fin prm.n => if (i : ℕ) < r then 1 else 0) *
          (↑P⁻¹ : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) :=
  matrix_isIdempotentElem_iff_exists_conj_idemDiag (Equiv.refl _)
    (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ))

/-- `idempotents (R_12 prm)` as a set (`R_12_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_12_idempotents_eq (prm : R_12.Param) :
    (idempotents (R_12 prm) : Set (R_12 prm)) =
      {x : R_12 prm | ∃ (P : (Matrix (Fin prm.n) (Fin prm.n) (ℚ))ˣ) (r : ℕ),
        r ≤ prm.n ∧
        (x : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) =
          (P : Matrix (Fin prm.n) (Fin prm.n) (ℚ)) *
          Matrix.diagonal (fun i : Fin prm.n => if (i : ℕ) < r then 1 else 0) *
          (↑P⁻¹ : Matrix (Fin prm.n) (Fin prm.n) (ℚ))} :=
  Set.ext fun y => R_12_mem_idempotents_iff (x := y)

end DartLean
