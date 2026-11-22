module

public import DartLean.Slop.Rings.R_14.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Triangular.UpperTriUnits
public import DartLean.Slop.Triangular.UpperTriSocle

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the upper triangular matrix ring: the matrices with zero diagonal (strictly
upper triangular matrices). -/
theorem R_14_mem_nilpotents_iff (prm : R_14.Param) (x : R_14 prm) :
    x ∈ nilpotents (R_14 prm) ↔ ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0 := by
  have h : IsNilpotent x ↔ UpperTri.diagHom prm.n ℚ x = 0 :=
    UpperTri.isNilpotent_iff_diagHom_eq_zero
  refine h.trans ?_
  rw [funext_iff]
  rfl

/-- `nilpotents (R_14 prm)` as a set (`R_14_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_14_nilpotents_eq (prm : R_14.Param) :
    (nilpotents (R_14 prm) : Set (R_14 prm)) =
      {x : R_14 prm | ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0} :=
  Set.ext fun y => R_14_mem_nilpotents_iff (x := y)

@[dart_ring_fact]
theorem R_14_units_eq (prm : R_14.Param) :
    units (R_14 prm) = {x | ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i ≠ 0} := by
  ext x
  exact UpperTri.isUnit_iff (show UpperTri.UT prm.n ℚ from x)

@[dart_ring_fact]
theorem R_14_zeroDivisors_eq (prm : R_14.Param) :
    zeroDivisors (R_14 prm) = {x | ∃ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0} := by
  have : IsArtinianRing (R_14 prm) := UpperTri.isArtinianRing_UT prm.n ℚ
  rw [zeroDivisors_eq_compl_units_of_artinian, R_14_units_eq]
  ext x
  exact not_forall_not

/-- **The Jacobson radical** of `T_n(ℚ)`: the strictly upper triangular matrices. -/
theorem R_14_mem_jacobson_iff (prm : R_14.Param) (x : R_14 prm) :
    x ∈ Ring.jacobson (R_14 prm) ↔ ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0 :=
  UpperTri.mem_jacobson_iff (show UpperTri.UT prm.n ℚ from x)

/-- `Ring.jacobson (R_14 prm)` as a set (`R_14_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_14_jacobson_eq (prm : R_14.Param) :
    (Ring.jacobson (R_14 prm) : Set (R_14 prm)) =
      {x : R_14 prm | ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0} :=
  Set.ext fun y => R_14_mem_jacobson_iff (x := y)

/-- **The prime radical** (`SUBSET_000011`) of `T_n`: the strictly upper triangular matrices. -/
theorem R_14_mem_primeRadical_iff (prm : R_14.Param) (x : R_14 prm) :
    x ∈ primeRadical (R_14 prm) ↔ ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0 :=
  UpperTri.mem_primeRadical_iff (show UpperTri.UT prm.n ℚ from x)

/-- `primeRadical (R_14 prm)` as a set (`R_14_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_14_primeRadical_eq (prm : R_14.Param) :
    (primeRadical (R_14 prm) : Set (R_14 prm)) =
      {x : R_14 prm | ∀ i, (show UpperTri.UT prm.n ℚ from x).val i i = 0} :=
  Set.ext fun y => R_14_mem_primeRadical_iff (x := y)

/-- **`SUB_8`**: the left socle of `T_n` is the set of matrices supported on the first row. -/
theorem R_14_mem_socle_iff (prm : R_14.Param) (x : R_14 prm) :
    x ∈ Ring.socle (R_14 prm) ↔
      ∀ i j : Fin prm.n, 0 < (i : ℕ) → (show UpperTri.UT prm.n ℚ from x).val i j = 0 :=
  UpperTri.mem_socle_iff (show UpperTri.UT prm.n ℚ from x)

/-- `Ring.socle (R_14 prm)` as a set (`R_14_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_14_socle_eq (prm : R_14.Param) :
    (Ring.socle (R_14 prm) : Set (R_14 prm)) =
      {x : R_14 prm | ∀ i j : Fin prm.n, 0 < (i : ℕ) → (show UpperTri.UT prm.n ℚ from x).val i j = 0}
        :=
  Set.ext fun y => R_14_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `T_n` is the set of matrices supported on the last column. -/
theorem R_14_mem_socle_op_iff (prm : R_14.Param) (x : (R_14 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_14 prm)ᵐᵒᵖ ↔
      ∀ i j : Fin prm.n, (j : ℕ) + 1 < prm.n → (show UpperTri.UT prm.n ℚ from x.unop).val i j = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  exact UpperTri.op_mem_socle_iff (show UpperTri.UT prm.n ℚ from x)

/-- `Ring.socle (R_14 prm)ᵐᵒᵖ` as a set (`R_14_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_14_socle_op_eq (prm : R_14.Param) :
    (Ring.socle (R_14 prm)ᵐᵒᵖ : Set ((R_14 prm)ᵐᵒᵖ)) =
      {x : (R_14 prm)ᵐᵒᵖ | ∀ i j : Fin prm.n, (j : ℕ) + 1 < prm.n →
        (show UpperTri.UT prm.n ℚ from x.unop).val i j = 0} :=
  Set.ext fun y => R_14_mem_socle_op_iff (x := y)

/-- **Idempotents** of `T_n`: the upper triangular matrices acting on `Kⁿ` as the projection onto a
subspace along a complement. -/
theorem R_14_mem_idempotents_iff (prm : R_14.Param) (x : R_14 prm) :
    x ∈ idempotents (R_14 prm) ↔
      ∃ (p q : Submodule (ℚ) (Fin prm.n → ℚ)) (h : IsCompl p q),
        Matrix.toLin' (show UpperTri.UT prm.n (ℚ) from x).val = p.projection q h :=
  upperTri_isIdempotentElem_iff_exists_projection (show UpperTri.UT prm.n (ℚ) from x)

/-- `idempotents (R_14 prm)` as a set (`R_14_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_14_idempotents_eq (prm : R_14.Param) :
    (idempotents (R_14 prm) : Set (R_14 prm)) =
      {x : R_14 prm | ∃ (p q : Submodule (ℚ) (Fin prm.n → ℚ)) (h : IsCompl p q), Matrix.toLin'
        (show UpperTri.UT prm.n (ℚ) from x).val = p.projection q h} :=
  Set.ext fun y => R_14_mem_idempotents_iff (x := y)

end DartLean
