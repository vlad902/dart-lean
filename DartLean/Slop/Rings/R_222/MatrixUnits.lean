module

public import DartLean.Slop.Rings.R_222.Def
public import DartLean.Slop.Rings.R_176.P_176

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # Entry-wise helpers for `R_222` (semi-Noetherian / semi-Artinian)

The scaled diagonal matrix units `c • E_{kk}` of `R_222 = ℚ·1 + I`, the row decomposition
`z = ∑_{i<n} E_{ii} z` of an element whose rows `≥ n` vanish, and the upper triangularity of
`R_222` read off entry-wise. -/

namespace R_222.SemiNA

/-- `c • E_{kk}` as an endomorphism. -/
noncomputable def ekEnd (k : ℕ) (c : ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  rankOne k (Finsupp.single k c)

theorem ekEnd_apply (k : ℕ) (c : ℚ) (v : ℕ →₀ ℚ) (i : ℕ) :
    ekEnd k c v i = if i = k then v k * c else 0 := by
  rw [ekEnd, rankOne_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

theorem ekEnd_mem (k : ℕ) (c : ℚ) : ekEnd k c ∈ R_222Sub := by
  refine ⟨rankOne_mem_R_176Sub fun m hm => Finsupp.single_eq_of_ne' hm.ne, 0, k + 1,
    fun i hi v => ?_⟩
  rw [ekEnd_apply, ite_eq_right (by omega), zero_mul]

/-- `c • E_{kk}` in `R_222`. -/
noncomputable def ek (k : ℕ) (c : ℚ) : R_222 := ⟨ekEnd k c, ekEnd_mem k c⟩

theorem toEnd_ek (k : ℕ) (c : ℚ) : R_222.toEnd (ek k c) = ekEnd k c := rfl

theorem entry_ek_self (k : ℕ) (c : ℚ) : entry (R_222.toEnd (ek k c)) k k = c := by
  rw [toEnd_ek, ekEnd, entry_rankOne_self, Finsupp.single_eq_same]

/-- Elements of `R_222` are upper triangular. -/
theorem entry_eq_zero (x : R_222) {i j : ℕ} (h : j < i) : entry (R_222.toEnd x) i j = 0 :=
  (R_222.toEnd_mem x).1 i j h

theorem toEnd_algebraMap (q : ℚ) (v : ℕ →₀ ℚ) (i : ℕ) :
    R_222.toEnd (algebraMap ℚ R_222 q) v i = q * v i := by
  change (algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) v i = q * v i
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Finsupp.smul_apply, smul_eq_mul]

/-- **Row decomposition**: if all rows `≥ n` of `z` vanish then `z = ∑_{i<n} E_{ii} z`. -/
theorem eq_sum_ek_mul (z : R_222) (n : ℕ) (hz : ∀ i, n ≤ i → ∀ v, R_222.toEnd z v i = 0) :
    z = ∑ i ∈ Finset.range n, ek i 1 * z := by
  classical
  refine R_222.toEnd_injective (LinearMap.ext fun v => Finsupp.ext fun j => ?_)
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply']
  simp_rw [map_mul, mul_apply_eq_comp, toEnd_ek, ekEnd_apply, mul_one]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hz j (not_lt.mp (fun h' => h (Finset.mem_range.mpr h'))) v

theorem exists_entry_ne_zero {x : R_222} (hx : x ≠ 0) :
    ∃ i j, entry (R_222.toEnd x) i j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hx (R_222.toEnd_injective ?_)
  rw [map_zero]
  refine LinearMap.ext fun v => Finsupp.ext fun i => ?_
  exact apply_eq_zero_of_forall _ v i fun k _ => hcon i k

end R_222.SemiNA

end DartLean
