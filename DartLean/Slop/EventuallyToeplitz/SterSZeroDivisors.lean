module

public import DartLean.Ring
public import DartLean.Slop.EventuallyToeplitz.SterSSymbol

@[expose] public section

/-! # Zero divisors of Šter's ring `S(A, F)`

A matrix `x ∈ S(A, F)` (column-finite, eventually Toeplitz with tail entries in `F`) is a zero
divisor iff it kills a nonzero column vector `c ∈ A^(ℕ)`, or a nonzero row vector `r ∈ A^ℕ` kills
it (`r x = 0`).  Both witnesses fit inside `S(A, F)`: a single column `c`, or a single row `r`,
has rows vanishing eventually, so its tail is `0`.
-/

universe u

namespace DartLean

namespace SterS

variable {A : Type u} [Ring A] {F : Type*} [CommRing F] [Algebra F A]

theorem mem_sub_of_rowsVanish {n : ℕ} {f : E A} (h : RowsVanish n f) : f ∈ sub A F :=
  ⟨isToeplitzTail_of_rowsVanish h, ⟨n, fun i j hi => by rw [h.entry hi j]; exact zero_mem _⟩⟩

/-- The matrix with column `0` equal to `c` and all other columns `0`. -/
noncomputable def colMat (c : W A) : E A := ofCols fun j => if j = 0 then c else 0

/-- The matrix with row `0` equal to `r` and all other rows `0`. -/
noncomputable def rowMat' (r : ℕ → A) : E A := ofCols fun j => Finsupp.single 0 (r j)

theorem entry_rowMat' (r : ℕ → A) (i j : ℕ) : entry (rowMat' r) i j = if i = 0 then r j else 0 := by
  rw [rowMat', entry_ofCols, Finsupp.single_apply]
  by_cases h : i = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem rowsVanish_colMat (c : W A) : RowsVanish (c.support.sup id + 1) (colMat c) :=
  rowsVanish_of_entry fun i j hi => by
    rw [colMat, entry_ofCols]
    split_ifs
    · refine Finsupp.notMem_support_iff.mp fun hc => ?_
      have := Finset.le_sup (f := id) hc
      simp only [id] at this
      omega
    · rfl

theorem rowsVanish_rowMat' (r : ℕ → A) : RowsVanish 1 (rowMat' r) :=
  rowsVanish_of_entry fun i j hi => by rw [entry_rowMat', ite_eq_right_iff.mpr (fun h => by omega)]

theorem exists_col_ne_zero {y : E A} (hy : y ≠ 0) : ∃ j, y (e j) ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (ext_entry fun i j => by rw [entry_def, h j]; rfl)

variable (F) in
/-- **Zero divisors of `S(A, F)`.** -/
theorem mem_zeroDivisors_sub_iff (x : sub A F) :
    x ∈ zeroDivisors (sub A F) ↔
      (∃ c : W A, c ≠ 0 ∧ x.val c = 0) ∨
        ∃ r : ℕ → A, r ≠ 0 ∧ ∀ j, ∑ k ∈ (x.val (e j)).support, r k * entry x.val k j = 0 := by
  classical
  simp only [zeroDivisors, Set.mem_ofPred_eq, mem_nonZeroDivisors_iff, not_and_or, not_forall,
    exists_prop]
  constructor
  · rintro (⟨y, hxy, hy⟩ | ⟨y, hyx, hy⟩)
    · obtain ⟨j, hj⟩ := exists_col_ne_zero (fun h => hy (Subtype.ext h))
      refine Or.inl ⟨y.val (e j), hj, ?_⟩
      have := congrArg (fun z : sub A F => z.val (e j)) hxy
      exact this
    · obtain ⟨j0, hj0⟩ := exists_col_ne_zero (fun h => hy (Subtype.ext h))
      obtain ⟨i, hij⟩ := Finsupp.ne_iff.mp hj0
      refine Or.inr ⟨fun k => entry y.val i k, fun h => hij (congrFun h j0), fun j => ?_⟩
      have := congrArg (fun z : sub A F => entry z.val i j) hyx
      rw [← entry_mul]
      exact this
  · rintro (⟨c, hc, hxc⟩ | ⟨r, hr, hrx⟩)
    · refine Or.inl ⟨⟨colMat c, mem_sub_of_rowsVanish (rowsVanish_colMat c)⟩, ?_, fun h => ?_⟩
      · refine Subtype.ext (ext_entry fun i j => ?_)
        change entry (x.val * colMat c) i j = entry (0 : E A) i j
        rw [entry_def, mul_apply_eq_comp, colMat, ofCols_e]
        split_ifs
        · rw [hxc]; rfl
        · rw [map_zero]; rfl
      · have := congrArg (fun z : sub A F => z.val (e 0)) h
        simp only [colMat, ofCols_e, ↓reduceIte] at this
        exact hc this
    · refine Or.inr ⟨⟨rowMat' r, mem_sub_of_rowsVanish (rowsVanish_rowMat' r)⟩, ?_, fun h => ?_⟩
      · refine Subtype.ext (ext_entry fun i j => ?_)
        change entry (rowMat' r * x.val) i j = entry (0 : E A) i j
        rw [entry_mul, entry_zero]
        simp_rw [entry_rowMat']
        split_ifs
        · exact hrx j
        · simp
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hr
        have := congrArg (fun z : sub A F => entry z.val 0 k) h
        simp only [entry_rowMat', ↓reduceIte] at this
        exact hk (this.trans (entry_zero 0 k))

end SterS

end DartLean
