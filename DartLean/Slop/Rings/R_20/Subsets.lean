module

public import DartLean.Slop.Rings.R_20.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Rings.R_17.Subsets
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Products.IdempotentsPi

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_20_nilpotents_eq :
    nilpotents (R_20) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℚ × R_17) (M := TriBimod ℚ R_17 R_17)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_20_mem_idempotents_iff (x : R_20) :
    x ∈ idempotents (R_20) ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) := by
  have : NoZeroDivisors ℚ := inferInstance
  exact Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := ℚ) (B := R_17) (N := R_17)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp)
    (fun b hb => IsIdempotentElem.iff_eq_zero_or_one.mp hb) x

/-- `idempotents (R_20)` as a set (`R_20_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_20_idempotents_eq :
    (idempotents (R_20) : Set R_20) =
      {x : R_20 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_20_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_20_units_eq : units R_20 = {x | (TrivSqZeroExt.fst x).1 ≠ 0 ∧ (TrivSqZeroExt.fst x).2 ≠ 0} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr isUnit_iff_ne_zero isUnit_iff_ne_zero))

@[dart_ring_fact]
theorem R_20_zeroDivisors_eq :
    zeroDivisors R_20 = {x | (TrivSqZeroExt.fst x).1 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0} := by
  ext x
  refine (Triangular.mem_zeroDivisors_iff (A := ℚ) (B := R_17) (N := R_17) x).trans ?_
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
    · left
      exact (smul_eq_zero.mp h).resolve_right hn
    · right
      rw [op_smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hn
  · rintro (h | h)
    · left
      exact ⟨1, one_ne_zero, by rw [h, zero_smul]⟩
    · right
      exact ⟨1, one_ne_zero, by rw [h]; simp⟩

/-- **The prime radical** of `[[ℚ, k], [0, k]]`: the strictly upper triangular matrices. -/
theorem R_20_mem_primeRadical_iff (x : R_20) :
    x ∈ primeRadical R_20 ↔ TrivSqZeroExt.fst x = 0 :=
  Triangular.mem_primeRadical_iff_of_jacobson_eq_bot (A := ℚ) (B := R_17) (N := R_17)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le) (p := x)

/-- `primeRadical R_20` as a set (`R_20_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_20_primeRadical_eq :
    (primeRadical R_20 : Set R_20) = {x : R_20 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_20_mem_primeRadical_iff (x := y)

/-- **`SUB_8` (left socle) for `RING_000020`**: the top row `[[ℚ, k], [0, 0]]`.  The top row is a
sum of minimal left ideals (`Triangular.mk_zero_mem_socle`, `ℚ` being a field), and an element of
the socle has a `k`-entry acting as zero on `k` (`Triangular.smul_eq_zero_of_mem_socle`). -/
theorem R_20_mem_socle_iff (x : R_20) : x ∈ Ring.socle R_20 ↔ x.fst.2 = 0 := by
  constructor
  · intro hx
    have h := Triangular.smul_eq_zero_of_mem_socle (A := ℚ) (B := R_17) (N := R_17) hx 1
    simpa using h
  · intro hx
    have := Triangular.mk_zero_mem_socle (A := ℚ) (B := R_17) (N := R_17) x.fst.1 x.snd.val
    rwa [← hx, Triangular.mk_fst_snd] at this

/-- `Ring.socle R_20` as a set (`R_20_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_20_socle_eq :
    (Ring.socle R_20 : Set R_20) = {x : R_20 | x.fst.2 = 0} :=
  Set.ext fun y => R_20_mem_socle_iff (x := y)

/-- **`SUB_7` (right socle) for `RING_000020`**: the right column `[[0, k], [0, k]]`.  It is a sum
of minimal right ideals (`Triangular.op_mk_zero_mem_socle`, `k` being a field), and an element of
the right socle has a `ℚ`-entry acting as zero on `k` (`Triangular.smul_eq_zero_of_mem_socle_op`). -/
theorem R_20_mem_socle_op_iff (x : R_20ᵐᵒᵖ) : x ∈ Ring.socle R_20ᵐᵒᵖ ↔ x.unop.fst.1 = 0 := by
  constructor
  · intro hx
    have h := Triangular.smul_eq_zero_of_mem_socle_op (A := ℚ) (B := R_17) (N := R_17) hx 1
    simpa using h
  · intro hx
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    rw [MulOpposite.unop_op] at hx
    have := Triangular.op_mk_zero_mem_socle (A := ℚ) (B := R_17) (N := R_17) y.fst.2 y.snd.val
    rwa [← hx, Triangular.mk_fst_snd] at this

/-- `Ring.socle R_20ᵐᵒᵖ` as a set (`R_20_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_20_socle_op_eq :
    (Ring.socle R_20ᵐᵒᵖ : Set R_20ᵐᵒᵖ) = {x : R_20ᵐᵒᵖ | x.unop.fst.1 = 0} :=
  Set.ext fun y => R_20_mem_socle_op_iff (x := y)

end DartLean
