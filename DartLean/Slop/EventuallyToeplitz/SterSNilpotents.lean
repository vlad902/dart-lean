module

public import Mathlib.Data.Matrix.Mul
public import DartLean.Slop.EventuallyToeplitz.SterSSymbol

@[expose] public section

/-! # Nilpotents of Šter's ring `S(A, F)`

A nilpotent `x ∈ S(A, F)` has nilpotent symbol in the field `F((X))`, so `ψ(x) = 0`: its rows
vanish past some `N`.  Such an `x` is the block row `[B ∗; 0 0]` with `B` its top-left `N × N`
block, and `x^{k+1} = [B^{k+1}, B^k ∗; 0 0]`; so `x` is nilpotent iff `B ∈ M_N(A)` is.
-/

universe u

namespace DartLean

namespace SterS

variable {A : Type u} [Ring A]

/-- The top-left `N × N` block of a column-finite matrix. -/
noncomputable def blk (N : ℕ) (f : E A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => entry f i j

theorem entry_mul_of_rowsVanish {N : ℕ} (f : E A) {g : E A} (hg : RowsVanish N g) (i j : ℕ) :
    entry (f * g) i j = ∑ k ∈ Finset.range N, entry f i k * entry g k j := by
  classical
  rw [entry_mul]
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    by_contra h
    exact Finsupp.mem_support_iff.mp hk (hg _ k (by omega))
  · rw [show entry g k j = 0 from Finsupp.notMem_support_iff.mp hk, mul_zero]

theorem blk_mul {N : ℕ} (f : E A) {g : E A} (hg : RowsVanish N g) :
    blk N (f * g) = blk N f * blk N g := by
  ext i j
  rw [blk, Matrix.of_apply, entry_mul_of_rowsVanish f hg, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range (fun k => entry f i k * entry g k j)]
  rfl

theorem blk_one (N : ℕ) : blk N (1 : E A) = 1 := by
  ext i j
  rw [blk, Matrix.of_apply, entry_one, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd (Fin.ext h'.symm) h),
      ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem blk_pow {N : ℕ} {f : E A} (hf : RowsVanish N f) (k : ℕ) :
    blk N (f ^ k) = blk N f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, blk_one]
  | succ k ih => rw [pow_succ, pow_succ, blk_mul _ hf, ih]

theorem isNilpotent_iff_blk {N : ℕ} {f : E A} (hf : RowsVanish N f) :
    IsNilpotent f ↔ IsNilpotent (blk N f) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← blk_pow hf, hk]
    ext i j
    simp [blk, entry_def]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ext_entry fun i j => ?_⟩
    rw [entry_zero]
    by_cases hi : i < N
    · rw [pow_succ, entry_mul_of_rowsVanish _ hf]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m < N := Finset.mem_range.mp hm
      have := congrFun (congrFun (blk_pow hf k) ⟨i, hi⟩) ⟨m, hm'⟩
      rw [hk] at this
      change entry (f ^ k) i m = 0 at this
      rw [this, zero_mul]
    · rw [pow_succ']
      exact (hf.mul_right _).entry (by omega) j

variable [Nontrivial A] {F : Type*} [Field F] [Algebra F A]

variable (F) in
/-- **Nilpotents of `S(A, F)`**: the matrices with rows vanishing past some `N` whose top-left
`N × N` block is a nilpotent matrix over `A`. -/
theorem isNilpotent_sub_iff (x : sub A F) :
    IsNilpotent x ↔ ∃ N, RowsVanish N (x : E A) ∧ IsNilpotent (blk N (x : E A)) := by
  constructor
  · intro h
    have h0 : symbol A F x = 0 := (h.map (symbol A F)).eq_zero
    obtain ⟨N, hN⟩ := (symbol_eq_zero_iff x).mp h0
    exact ⟨N, hN, (isNilpotent_iff_blk hN).mp (h.map (sub A F).subtype)⟩
  · rintro ⟨N, hN, hB⟩
    obtain ⟨k, hk⟩ := (isNilpotent_iff_blk hN).mpr hB
    exact ⟨k, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hk)⟩

end SterS

end DartLean
