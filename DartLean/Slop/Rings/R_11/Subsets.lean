module

public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_11_units_eq (prm : R_11.Param) :
    units (R_11 prm) = {A | Matrix.det (n := Fin prm.n) (R := ZMod 2) A ≠ 0} := by
  ext A
  change IsUnit (A : Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Iff.rfl

@[dart_ring_fact]
theorem R_11_zeroDivisors_eq (prm : R_11.Param) :
    zeroDivisors (R_11 prm) = {A | Matrix.det (n := Fin prm.n) (R := ZMod 2) A = 0} := by
  have : IsArtinianRing (R_11 prm) := inferInstanceAs (IsArtinianRing (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)))
  rw [zeroDivisors_eq_compl_units_of_artinian, R_11_units_eq]
  ext A
  exact not_not

/-- **Nilpotents** of `M_n`: the matrices `A` with `A ^ n = 0`. -/
theorem R_11_mem_nilpotents_iff (prm : R_11.Param) (x : R_11 prm) :
    x ∈ nilpotents (R_11 prm) ↔
      (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x) ^ prm.n = 0 := by
  have h := matrix_isNilpotent_iff_pow_card_eq_zero
    (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x)
  rw [Fintype.card_fin] at h
  exact h

/-- `nilpotents (R_11 prm)` as a set (`R_11_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_11_nilpotents_eq (prm : R_11.Param) :
    (nilpotents (R_11 prm) : Set (R_11 prm)) =
      {x : R_11 prm | (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x) ^ prm.n = 0} :=
  Set.ext fun y => R_11_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_n`: the matrices acting on `Kⁿ` as the projection onto a subspace along a
complement. -/
theorem R_11_mem_idempotents_iff (prm : R_11.Param) (x : R_11 prm) :
    x ∈ idempotents (R_11 prm) ↔
      ∃ (p q : Submodule (ZMod 2) (Fin prm.n → ZMod 2)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x)

/-- `idempotents (R_11 prm)` as a set (`R_11_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_11_idempotents_eq (prm : R_11.Param) :
    (idempotents (R_11 prm) : Set (R_11 prm)) =
      {x : R_11 prm | ∃ (p q : Submodule (ZMod 2) (Fin prm.n → ZMod 2)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from x) = p.projection q h} :=
  Set.ext fun y => R_11_mem_idempotents_iff (x := y)

end DartLean
