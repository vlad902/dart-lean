module

public import DartLean.Slop.Rings.R_152.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Endomorphism.MatrixIdempotentConj
public import DartLean.Slop.Endomorphism.MatrixNilpotentCharpoly
public import DartLean.Slop.Rings.R_152.Properties

@[expose] public section

namespace DartLean

/-- `R_152` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_152_zeroDivisors_eq : zeroDivisors R_152 = (units R_152)ᶜ := by
  have : IsArtinianRing R_152 := P_63_left_R_152
  exact zeroDivisors_eq_compl_units_of_artinian

/-- A unit of `Cℓ_{2,1}(ℝ) ≅ M₂(ℝ) × M₂(ℝ)` is a pair of invertible matrices. -/
theorem R_152_mem_units_iff (x : R_152) :
    x ∈ units R_152 ↔ x.1.det ≠ 0 ∧ x.2.det ≠ 0 := by
  change IsUnit (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ↔ _
  rw [Prod.isUnit_iff, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- `units R_152` as a set (`R_152_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_152_units_eq :
    (units R_152 : Set R_152) = {x : R_152 | x.1.det ≠ 0 ∧ x.2.det ≠ 0} :=
  Set.ext fun y => R_152_mem_units_iff (x := y)

/-- **Nilpotents** of `Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`: the pairs `(A, B)` of matrices with zero
trace and zero determinant. -/
theorem R_152_mem_nilpotents_iff (x : R_152) :
    x ∈ nilpotents R_152 ↔
      (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1.trace = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1.det = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2.trace = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2.det = 0 := by
  obtain ⟨a, b⟩ := (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
  have ha := matrix_fin_two_isNilpotent_iff a
  have hb := matrix_fin_two_isNilpotent_iff b
  change IsNilpotent ((a, b) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    rw [Prod.pow_mk, Prod.mk_eq_zero] at hk
    obtain ⟨h1, h2⟩ := ha.mp ⟨k, hk.1⟩
    obtain ⟨h3, h4⟩ := hb.mp ⟨k, hk.2⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := ha.mpr ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := hb.mpr ⟨h3, h4⟩
    refine ⟨i + j, ?_⟩
    rw [Prod.pow_mk, pow_add, pow_add, hi, hj]
    simp

/-- `nilpotents R_152` as a set (`R_152_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_152_nilpotents_eq :
    (nilpotents R_152 : Set R_152) =
      {x : R_152 | (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1.trace = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1.det = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2.trace = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2.det = 0} :=
  Set.ext fun y => R_152_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_2(ℝ) × M_2(ℝ)`: pairs of matrices each conjugate to a standard
diagonal idempotent `diag(1_r, 0)` (`r ∈ {0, 1, 2}`). -/
theorem R_152_mem_idempotents_iff (x : R_152) :
    x ∈ idempotents R_152 ↔
      (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (r : ℕ), r ≤ 2 ∧
          (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1 =
            (P : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) < r then 1 else 0) *
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (r : ℕ), r ≤ 2 ∧
          (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2 =
            (P : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) < r then 1 else 0) *
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨a, b⟩ := (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
  change (a, b) * (a, b) = (a, b) ↔ _
  rw [Prod.mk_mul_mk, Prod.mk.injEq]
  exact and_congr (matrix_isIdempotentElem_iff_exists_conj_idemDiag (Equiv.refl _) a)
    (matrix_isIdempotentElem_iff_exists_conj_idemDiag (Equiv.refl _) b)

/-- `idempotents R_152` as a set (`R_152_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_152_idempotents_eq :
    (idempotents R_152 : Set R_152) =
      {x : R_152 |
        (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (r : ℕ), r ≤ 2 ∧
          (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).1 =
            (P : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) < r then 1 else 0) *
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (r : ℕ), r ≤ 2 ∧
          (x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ).2 =
            (P : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) < r then 1 else 0) *
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ))} :=
  Set.ext fun y => R_152_mem_idempotents_iff (x := y)

end DartLean
