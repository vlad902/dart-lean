module

public import DartLean.Slop.EventuallyToeplitz.SterSBlock

@[expose] public section

namespace DartLean

namespace SterS

universe u

/-! # Cutting `M_ℕ(A)` by the projection on the first `h` coordinates

Generic facts about `block h 1 = Σ_{i<h} e_ii ∈ M_ℕ(A)` (moved here from
`Slop/Rings/R_67/P_52.lean`, where they were first used, so that the proof of Šter's Theorem 5.4
in `Slop/SterTheorem54/` can share them): its products with an arbitrary `f` are read off
entrywise, the corner `block h 1 · f · block h 1` is the block of the top-left entries of `f`,
and when `f ≡ c·1` modulo rows `≥ h` the lower blocks of `f` are `0` and `c·(1 − block h 1)`.
Also `matMap`, `Matrix.map` along a non-unital ring map.
-/

section Ring

variable {R : Type*} [Ring R]

/-- `Matrix.map` along a non-unital ring map. -/
def matMap {α β : Type*} [Ring α] [Ring β] {m : Type*} [Fintype m] [DecidableEq m]
    (φ : α →ₙ+* β) : Matrix m m α →ₙ+* Matrix m m β where
  toFun M := M.map φ
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  map_zero' := by ext; simp
  map_add' M N := by ext; simp

theorem matMap_one {α β : Type*} [Ring α] [Ring β] {m : Type*} [Fintype m] [DecidableEq m]
    (φ : α →ₙ+* β) : matMap (m := m) φ 1 = Matrix.diagonal fun _ => φ 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    change ((1 : Matrix m m α).map φ) i i = _
    simp
  · change ((1 : Matrix m m α).map φ) i j = _
    simp [Matrix.one_apply_ne h, h]

theorem id_low (P f : R) : (1 - P) * f * P = f * P - P * (f * P) := by noncomm_ring

theorem id_lowRight (P f : R) :
    (1 - P) * f * (1 - P) = f - P * f - f * P + P * f * P := by noncomm_ring

end Ring


section Cut

open SterS

variable {A : Type u} [Ring A]

theorem entry_block_one (h i j : ℕ) :
    entry (block h (1 : Matrix (Fin h) (Fin h) A)) i j = if i < h ∧ j = i then 1 else 0 := by
  rw [entry_block]
  by_cases hi : i < h
  · by_cases hj : j < h
    · rw [dite_eq_left hi, dite_eq_left hj, Matrix.one_apply]
      by_cases hij : j = i
      · subst hij; simp [hi]
      · rw [ite_eq_right (fun h' => hij (congrArg Fin.val h').symm), ite_eq_right (fun h' => hij h'.2)]
    · rw [dite_eq_left hi, dite_eq_right hj, ite_eq_right (fun h' : i < h ∧ j = i => hj (h'.2 ▸ hi))]
  · rw [dite_eq_right hi, ite_eq_right (fun h' => hi h'.1)]

theorem entry_block_one_mul (h : ℕ) (f : E A) (i j : ℕ) :
    entry (block h 1 * f) i j = if i < h then entry f i j else 0 := by
  classical
  rw [entry_mul]
  simp_rw [entry_block_one]
  by_cases hi : i < h
  · rw [ite_eq_left hi]
    by_cases hs : i ∈ (f (SterS.e j)).support
    · rw [Finset.sum_eq_single_of_mem i hs]
      · simp [hi]
      · intro k _ hk
        simp [hk]
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff] at hs
        exact hs.symm
      · intro k hk
        have : k ≠ i := fun h' => hs (h' ▸ hk)
        simp [this]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun k _ => by simp [hi]

theorem entry_mul_block_one (h : ℕ) (f : E A) (i j : ℕ) :
    entry (f * block h 1) i j = if j < h then entry f i j else 0 := by
  classical
  rw [entry_mul]
  simp_rw [entry_block_one]
  by_cases hj : j < h
  · rw [ite_eq_left hj]
    by_cases hs : j ∈ ((block h (1 : Matrix (Fin h) (Fin h) A)) (SterS.e j)).support
    · rw [Finset.sum_eq_single_of_mem j hs]
      · simp [hj]
      · intro k _ hk
        simp [Ne.symm hk]
    · -- then `1 = 0` in `A`
      have h0 : entry (block h (1 : Matrix (Fin h) (Fin h) A)) j j = 0 := by
        rw [entry_def]; exact Finsupp.notMem_support_iff.1 hs
      rw [entry_block_one, ite_eq_left ⟨hj, rfl⟩] at h0
      have hsub : ∀ z : A, z = 0 := fun z => by rw [← mul_one z, h0, mul_zero]
      rw [hsub (entry f i j)]
      exact Finset.sum_eq_zero fun k _ => hsub _
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hk : k < h
      · have : j ≠ k := fun h' => hj (h' ▸ hk)
        simp [this]
      · simp [hk]

theorem block_zero (h : ℕ) : block h (0 : Matrix (Fin h) (Fin h) A) = 0 :=
  ext_entry fun p q => by
    rw [entry_block, entry_zero]
    split_ifs <;> rfl

theorem block_one_mul_block_one (h : ℕ) :
    (block h 1 : E A) * block h 1 = block h 1 := by
  rw [block_mul, one_mul]

/-- **The corner of `f` at the first `h` coordinates is the block of its top-left entries.** -/
theorem block_one_mul_mul_block_one (h : ℕ) (f : E A) :
    block h 1 * f * block h 1 = block h (Matrix.of fun a b : Fin h => entry f a b) :=
  ext_entry fun p q => by
    rw [entry_mul_block_one, entry_block_one_mul, entry_block]
    by_cases hp : p < h <;> by_cases hq : q < h <;> simp [hp, hq]

theorem entry_diag_mul (c : A) (f : E A) (i j : ℕ) :
    entry (diag c * f) i j = c * entry f i j := rfl

/-- If `f ≡ c·1` modulo matrices whose rows vanish from `h` on, the lower-left block of `f`
(rows `≥ h`, columns `< h`) is zero. -/
theorem low_eq_zero {h : ℕ} {f : E A} {c : A} (hf : SterS.RowsVanish h (f - diag c)) :
    (1 - block h 1) * f * block h 1 = 0 :=
  ext_entry fun p q => by
    rw [id_low (R := E A), entry_sub, entry_block_one_mul, entry_mul_block_one, entry_zero]
    by_cases hp : p < h
    · rw [ite_eq_left hp, sub_self]
    · rw [ite_eq_right hp, sub_zero]
      split_ifs with hq
      · have h1 := hf.entry (not_lt.1 hp) q
        rw [entry_sub, entry_diag, ite_eq_right (by omega), sub_zero] at h1
        exact h1
      · rfl

/-- …and its lower-right block is `c·(1 − P)`. -/
theorem lowRight_eq {h : ℕ} {f : E A} {c : A} (hf : SterS.RowsVanish h (f - diag c)) :
    (1 - block h 1) * f * (1 - block h 1) = diag c * (1 - block h 1) :=
  ext_entry fun p q => by
    rw [id_lowRight (R := E A), entry_add, entry_sub, entry_sub, entry_block_one_mul, entry_mul_block_one,
      entry_mul_block_one, entry_block_one_mul, entry_diag_mul, entry_sub, entry_one,
      entry_block_one]
    by_cases hp : p < h
    · by_cases hq : q < h
      · simp [hp, hq]
      · simp only [hp, hq, ite_true, ite_false, true_and]
        have : q ≠ p := fun h' => hq (h' ▸ hp)
        simp [this]
    · have h1 := hf.entry (not_lt.1 hp) q
      rw [entry_sub, entry_diag, sub_eq_zero] at h1
      rw [h1]
      by_cases hq : q < h
      · have : q ≠ p := fun h' => hp (h' ▸ hq)
        simp [hp, hq, this]
      · by_cases hqp : q = p <;> simp [hp, hq, hqp]

/-- A central scalar matrix commutes with everything. -/
theorem diag_mul_comm {c : A} (hc : ∀ b : A, c * b = b * c) (f : E A) :
    diag c * f = f * diag c := by
  have hd : ∀ v : W A, diag c v = MulOpposite.op c • v := fun v =>
    Finsupp.ext fun i => by
      rw [diag_apply, Finsupp.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hc]
  refine LinearMap.ext fun v => ?_
  change diag c (f v) = f (diag c v)
  rw [hd, hd, map_smul]

theorem rowsVanish_block (h : ℕ) (M : Matrix (Fin h) (Fin h) A) : SterS.RowsVanish h (block h M) :=
  SterS.rowsVanish_of_entry fun i j hi => by
    rw [entry_block, dite_eq_right (by omega)]

end Cut

end SterS

end DartLean
