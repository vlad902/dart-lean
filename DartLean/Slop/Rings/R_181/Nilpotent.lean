module

public import DartLean.Slop.Rings.R_181.Def

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # Nilpotency in `T_{2^n}(ℚ)` and in `RING_000181`

An upper triangular matrix over a field is nilpotent exactly when its diagonal vanishes.  Both
directions are elementary here:

* the diagonal `A ↦ (i ↦ A_{ii})` is a **ring homomorphism** `T_{2^n}(ℚ) →+* ∏_{I n} ℚ`
  (`BlockDoubling.utDiag`), because for upper triangular `A`, `B` the sum `∑_k A_{ik} B_{ki}`
  has only the `k = i` term; and `∏ ℚ` is reduced, so a nilpotent matrix has zero diagonal;
* conversely, a *strictly* upper triangular `A` satisfies `rk i + k ≤ rk j` whenever
  `(Aᵏ)_{ij} ≠ 0` (`BlockDoubling.sut_pow_apply`), and `rk` lands in `[0, 2ⁿ)`, so
  `A^{2ⁿ} = 0`.

Nilpotency in the limit is nilpotency at any level (`isNilpotent_ι_iff`), because `R_181.ι n` is
an injective ring homomorphism.  This is what `P_33` (NI) and `P_6` (semiprimitive, refuted by the
`2 × 2` matrix unit) run on. -/

namespace BlockDoubling

/-- `A` is **strictly** upper triangular for the order induced by `rk`. -/
def SUT (n : ℕ) (A : Mat n) : Prop := ∀ i j, rk n j ≤ rk n i → A i j = 0

/-- Each power of a strictly upper triangular matrix pushes the rank up by one more step. -/
theorem sut_pow_apply {n : ℕ} {A : Mat n} (hA : SUT n A) :
    ∀ (k : ℕ) (i j : I n), (A ^ k) i j ≠ 0 → rk n i + k ≤ rk n j := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero] at h
    have hij : i = j := by
      by_contra hc
      exact h (Matrix.one_apply_ne hc)
    subst hij
    omega
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (A ^ k) i t ≠ 0 := fun hc => ht (by rw [hc, zero_mul])
    have h2 : A t j ≠ 0 := fun hc => ht (by rw [hc, mul_zero])
    have h3 := ih i t h1
    have h4 : rk n t < rk n j := by
      by_contra hc
      exact h2 (hA t j (not_lt.mp hc))
    omega

theorem sut_pow_eq_zero {n : ℕ} {A : Mat n} (hA : SUT n A) : A ^ (2 ^ n) = 0 := by
  ext i j
  by_contra hc
  have h := sut_pow_apply hA (2 ^ n) i j (by simpa using hc)
  have := rk_lt n j
  omega

/-! ### The diagonal of an upper triangular matrix -/

/-- The diagonal of `A ∈ T_{2^n}(ℚ)`. -/
def utDiagFun {n : ℕ} (A : Tri n) : I n → ℚ := fun i => (A : Mat n) i i

theorem utDiagFun_mul {n : ℕ} (A B : Tri n) :
    utDiagFun (A * B) = utDiagFun A * utDiagFun B := by
  funext i
  change ((A : Mat n) * (B : Mat n)) i i = (A : Mat n) i i * (B : Mat n) i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro b _ hb
    rcases lt_or_ge (rk n b) (rk n i) with h | h
    · rw [A.property i b h, zero_mul]
    · rcases eq_or_lt_of_le h with h' | h'
      · exact absurd (rk_injective n h'.symm) hb
      · rw [B.property b i h', mul_zero]
  · intro hc
    exact absurd (Finset.mem_univ i) hc

/-- **The diagonal is a ring homomorphism `T_{2^n}(ℚ) →+* ∏_{I n} ℚ`.** -/
def utDiag (n : ℕ) : Tri n →+* (I n → ℚ) where
  toFun := utDiagFun
  map_one' := by
    funext i
    change (1 : Mat n) i i = 1
    exact Matrix.one_apply_eq i
  map_mul' := utDiagFun_mul
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem utDiag_apply {n : ℕ} (A : Tri n) (i : I n) :
    utDiag n A i = (A : Mat n) i i := rfl

theorem sut_of_utDiag_eq_zero {n : ℕ} {A : Tri n} (h : utDiag n A = 0) :
    SUT n (A : Mat n) := by
  intro i j hji
  rcases lt_or_eq_of_le hji with h1 | h1
  · exact A.property i j h1
  · have hij : j = i := rk_injective n h1
    subst hij
    exact congrFun h j

theorem isNilpotent_of_utDiag_eq_zero {n : ℕ} {A : Tri n} (h : utDiag n A = 0) :
    IsNilpotent A := by
  refine ⟨2 ^ n, Subtype.ext ?_⟩
  have hcoe : ((A ^ (2 ^ n) : Tri n) : Mat n) = (A : Mat n) ^ (2 ^ n) := by
    push_cast
    rfl
  rw [hcoe, sut_pow_eq_zero (sut_of_utDiag_eq_zero h)]
  rfl

theorem utDiag_eq_zero_of_isNilpotent {n : ℕ} {A : Tri n} (h : IsNilpotent A) :
    utDiag n A = 0 :=
  (h.map (utDiag n)).eq_zero

/-- **An upper triangular matrix is nilpotent iff its diagonal vanishes.** -/
theorem isNilpotent_tri_iff {n : ℕ} {A : Tri n} : IsNilpotent A ↔ utDiag n A = 0 :=
  ⟨utDiag_eq_zero_of_isNilpotent, isNilpotent_of_utDiag_eq_zero⟩

end BlockDoubling

/-! ### Levelling in the limit -/

namespace R_181

/-- Two elements of the limit are represented at a common level. -/
theorem exists_common (a b : R_181) :
    ∃ (n : ℕ) (A B : Tri n), a = ι n A ∧ b = ι n B := by
  induction a, b using DirectLimit.induction₂ with
  | ih i x y => exact ⟨i, x, y, rfl, rfl⟩

/-- Three elements of the limit are represented at a common level. -/
theorem exists_common₃ (a b c : R_181) :
    ∃ (n : ℕ) (A B C : Tri n), a = ι n A ∧ b = ι n B ∧ c = ι n C := by
  induction a, b, c using DirectLimit.induction₃ with
  | ih i x y z => exact ⟨i, x, y, z, rfl, rfl, rfl⟩

theorem isNilpotent_ι_iff (n : ℕ) (A : Tri n) : IsNilpotent (ι n A) ↔ IsNilpotent A := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ι_injective n ?_⟩
    rw [map_pow, hk, map_zero]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, hk, map_zero]⟩

end R_181

end DartLean
