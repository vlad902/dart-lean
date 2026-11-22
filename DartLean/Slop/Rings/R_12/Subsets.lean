module

public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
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

/-- **Nilpotents** of `M_n`: the matrices `A` with `A ^ n = 0`. -/
theorem R_12_mem_nilpotents_iff (prm : R_12.Param) (x : R_12 prm) :
    x ∈ nilpotents (R_12 prm) ↔
      (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x) ^ prm.n = 0 := by
  have h := matrix_isNilpotent_iff_pow_card_eq_zero
    (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x)
  rw [Fintype.card_fin] at h
  exact h

/-- `nilpotents (R_12 prm)` as a set (`R_12_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_12_nilpotents_eq (prm : R_12.Param) :
    (nilpotents (R_12 prm) : Set (R_12 prm)) =
      {x : R_12 prm | (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x) ^ prm.n = 0} :=
  Set.ext fun y => R_12_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_n`: the matrices acting on `Kⁿ` as the projection onto a subspace along a
complement. -/
theorem R_12_mem_idempotents_iff (prm : R_12.Param) (x : R_12 prm) :
    x ∈ idempotents (R_12 prm) ↔
      ∃ (p q : Submodule (ℚ) (Fin prm.n → ℚ)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x)

/-- `idempotents (R_12 prm)` as a set (`R_12_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_12_idempotents_eq (prm : R_12.Param) :
    (idempotents (R_12 prm) : Set (R_12 prm)) =
      {x : R_12 prm | ∃ (p q : Submodule (ℚ) (Fin prm.n → ℚ)) (h : IsCompl p q), Matrix.toLin'
        (show Matrix (Fin prm.n) (Fin prm.n) (ℚ) from x) = p.projection q h} :=
  Set.ext fun y => R_12_mem_idempotents_iff (x := y)

end DartLean
