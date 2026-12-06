module

public import DartLean.Slop.Rings.R_222.Def
public import DartLean.Slop.Endomorphism.EndFinsuppTranspose
public import DartLean.Slop.Matrix.MatrixUnitRefutations

@[expose] public section

namespace DartLean

open EndFinsupp MatrixUnits

/-! # `R_222` as upper triangular matrices over `ℚ`

An element `x` of `R_222` is an upper triangular column-finite `ℕ × ℕ` matrix over `ℚ`; we read
its entries with `R_222.e x i j`.  Products are matrix products (`e_mul`), `x` is determined by
its entries (`ext222`), and `E i j ∈ R_222` (`i ≤ j`) are the matrix units. -/

namespace R_222

/-! ### Entries of `R_222` -/

/-- The `(i, j)` entry of `x ∈ R_222`. -/
noncomputable def e (x : R_222) (i j : ℕ) : ℚ := entry (R_222.toEnd x) i j

theorem e_eq_zero_of_lt (x : R_222) {i j : ℕ} (h : j < i) : e x i j = 0 :=
  (R_222.toEnd_mem x).1 i j h

theorem ext222 {x y : R_222} (h : ∀ i j, e x i j = e y i j) : x = y :=
  R_222.toEnd_injective (ext_of_entry h)

theorem e_mul (x y : R_222) (i j : ℕ) :
    e (x * y) i j = ∑ k ∈ Finset.range (j + 1), e x i k * e y k j := by
  unfold e
  rw [map_mul, entry_mul, Finsupp.sum_of_support_subset _ (s := Finset.range (j + 1))]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) ((R_222.toEnd_mem y).1 k j (by omega))
  · intro k _
    simp

theorem e_add (x y : R_222) (i j : ℕ) : e (x + y) i j = e x i j + e y i j := by
  simp [e, entry_def]

theorem e_zero (i j : ℕ) : e 0 i j = 0 := by
  simp [e, entry_def]

theorem e_neg (x : R_222) (i j : ℕ) : e (-x) i j = -e x i j := by
  simp [e, entry_def]

theorem e_sub (x y : R_222) (i j : ℕ) : e (x - y) i j = e x i j - e y i j := by
  simp [e, entry_def]

theorem e_one (i j : ℕ) : e 1 i j = if i = j then 1 else 0 := by
  simp only [e, entry_def, map_one, one_apply_eq_self, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → R_222) (i j : ℕ) :
    e (∑ a ∈ s, f a) i j = ∑ a ∈ s, e (f a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, e_add, ih]

/-- The scalar part of `x ∈ R_222`: `x` agrees with `c · 1` on all rows `≥ n`. -/
theorem exists_scalar (x : R_222) :
    ∃ c : ℚ, ∃ n : ℕ, ∀ i, n ≤ i → ∀ j, e x i j = if i = j then c else 0 := by
  obtain ⟨c, n, hn⟩ := (R_222.toEnd_mem x).2
  refine ⟨c, n, fun i hi j => ?_⟩
  rw [e, entry_def, hn i hi, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-! ### Matrix units of `R_222` -/

theorem mu_mem_R_222Sub {i j : ℕ} (h : i ≤ j) : mu i j ∈ R_222Sub :=
  ⟨rankOne_single_mem_R_176Sub' h, 0, i + 1, fun k hk v => by
    simp [mu, show i ≠ k by omega]⟩

/-- The matrix unit `E_{ij} ∈ R_222` (junk `0` below the diagonal). -/
noncomputable def E (i j : ℕ) : R_222 :=
  if h : i ≤ j then ⟨mu i j, mu_mem_R_222Sub h⟩ else 0

theorem toEnd_E {i j : ℕ} (h : i ≤ j) : R_222.toEnd (E i j) = mu i j := by
  rw [E, dite_eq_left h]; rfl

theorem e_E {i j : ℕ} (h : i ≤ j) (k l : ℕ) : e (E i j) k l = if k = i ∧ l = j then 1 else 0 := by
  rw [e, toEnd_E h, entry_def, mu_apply_single]
  by_cases hl : l = j
  · subst hl; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · simp [hl]

theorem E_mul_E {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) :
    E i j * E k l = if j = k then E i l else 0 := by
  apply R_222.toEnd_injective
  rw [map_mul, toEnd_E hij, toEnd_E hkl, mu_mul]
  split_ifs with h
  · subst h; rw [toEnd_E (hij.trans hkl)]
  · rw [map_zero]

theorem E_ne_zero {i j : ℕ} (h : i ≤ j) : E i j ≠ 0 := fun h0 => by
  have := congrArg R_222.toEnd h0
  rw [toEnd_E h, map_zero] at this
  exact mu_ne_zero i j this

theorem e_smul (q : ℚ) (x : R_222) (i j : ℕ) : e (q • x) i j = q * e x i j := by
  simp [e, entry_def, R_222.toEnd]

end R_222

end DartLean
