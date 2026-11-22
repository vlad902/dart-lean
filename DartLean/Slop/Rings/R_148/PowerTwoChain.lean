module

public import DartLean.Slop.Rings.R_158.Def

@[expose] public section

namespace DartLean

open MvPolynomial

namespace R_148

/-! # The annihilator chain for `RING_000148`: the powers of `2` are `3`-AP free

DART's recorded reason is *"the powers of 2 is known to be a 3-AP free sequence.  Let
`pₙ = ∏_{i=0}^n x_{2^i}` and `aₙ = x_{3·2^{n-1}}`; then `aₙ` annihilates `pₙ` but not `p_{n-1}`."*

No Szemerédi/van der Waerden input is needed: for this *specific* sequence progression-freeness is
a two-line inequality.  Indeed if `2^α, 2^β, 2^γ` is an increasing progression then
`2^α + 2^γ = 2^{β+1}`, while `β < γ` already gives `2^{β+1} ≤ 2^γ` — impossible since `2^α > 0`.
The single extra index `3·2ⁿ` is handled the same way: it is strictly larger than every `2^i`
with `i ≤ n`, so it can only be the *last* term of a progression, and then
`2^α + 3·2ⁿ = 2^{β+1} ≤ 2^{n+1} = 2·2ⁿ < 3·2ⁿ`, again impossible. -/

private theorem tp_pos (i : ℕ) : (0 : ℤ) < 2 ^ i := by positivity

private theorem tp_mono {i j : ℕ} (h : i ≤ j) : (2 : ℤ) ^ i ≤ 2 ^ j :=
  pow_le_pow_right₀ (by norm_num) h

private theorem tp_lt {i j : ℕ} (h : (2 : ℤ) ^ i < 2 ^ j) : i < j := by
  by_contra hc
  exact absurd (tp_mono (Nat.le_of_not_lt hc)) (by omega)

/-- The index set of `pₙ · x_{3·2ⁿ}`: the powers `2⁰, …, 2ⁿ` together with `3·2ⁿ`. -/
def Pow2Set (n : ℕ) : Set ℤ := {j | (∃ i ≤ n, j = (2 : ℤ) ^ i) ∨ j = 3 * 2 ^ n}

/-- `Pow2Set n` contains no three-term arithmetic progression. -/
theorem pow2Set_progressionFree (n : ℕ) (z a : ℤ) (ha : 0 < a) :
    ¬(z ∈ Pow2Set n ∧ z + a ∈ Pow2Set n ∧ z + 2 * a ∈ Pow2Set n) := by
  rintro ⟨h1, h2, h3⟩
  have hle : ∀ j ∈ Pow2Set n, j ≤ 3 * 2 ^ n := by
    rintro j (⟨i, hi, rfl⟩ | rfl)
    · have h := tp_mono hi
      have h' := tp_pos n
      linarith
    · exact le_refl _
  rcases h1 with ⟨i1, hi1, e1⟩ | e1
  · rcases h2 with ⟨i2, hi2, e2⟩ | e2
    · rcases h3 with ⟨i3, hi3, e3⟩ | e3
      · -- all three are powers of two
        have harith : (2 : ℤ) ^ i1 + 2 ^ i3 = 2 * 2 ^ i2 := by
          rw [← e1, ← e2, ← e3]; ring
        have h12 : i1 < i2 := tp_lt (by rw [← e1, ← e2]; linarith)
        have h23 : i2 < i3 := tp_lt (by rw [← e2, ← e3]; linarith)
        have hstep : (2 : ℤ) ^ (i2 + 1) ≤ 2 ^ i3 := tp_mono (by omega)
        have hpow : (2 : ℤ) ^ (i2 + 1) = 2 * 2 ^ i2 := by ring
        have := tp_pos i1
        linarith
      · -- `z + 2a = 3·2ⁿ`
        have harith : (2 : ℤ) ^ i1 + 3 * 2 ^ n = 2 * 2 ^ i2 := by
          rw [← e1, ← e3, ← e2]; ring
        have h2n : (2 : ℤ) ^ i2 ≤ 2 ^ n := tp_mono hi2
        have := tp_pos i1
        linarith
    · -- `z + a = 3·2ⁿ`, so `z + 2a > 3·2ⁿ`
      have := hle _ h3
      omega
  · -- `z = 3·2ⁿ`, so `z + a > 3·2ⁿ`
    have := hle _ h2
    omega

/-! ### The polynomials `pₙ` -/

/-- `pₙ = x_{2⁰} x_{2¹} ⋯ x_{2ⁿ}`, as a polynomial. -/
noncomputable def pe (n : ℕ) : MvPolynomial ℤ ℚ := ∏ i ∈ Finset.range (n + 1), X ((2 : ℤ) ^ i)

/-- The exponent vector of `pₙ`. -/
noncomputable def pexp (n : ℕ) : ℤ →₀ ℕ := ∑ i ∈ Finset.range (n + 1), Finsupp.single ((2 : ℤ) ^ i) 1

theorem pe_eq (n : ℕ) : pe n = monomial (pexp n) 1 := by
  induction n with
  | zero => simp [pe, pexp, X]
  | succ k ih =>
      have hs : pexp (k + 1) = pexp k + Finsupp.single ((2 : ℤ) ^ (k + 1)) 1 := by
        rw [pexp, pexp, Finset.sum_range_succ]
      rw [pe, Finset.prod_range_succ, ← pe, ih, X, monomial_mul_monomial, mul_one, hs]

/-- `pₙ₊₁ x_{3·2ⁿ} = 0`: the indices `2ⁿ, 2ⁿ⁺¹, 3·2ⁿ` form a progression with difference `2ⁿ`. -/
theorem pe_succ_mul_mem (n : ℕ) : pe (n + 1) * X ((3 : ℤ) * 2 ^ n) ∈ R_158Ideal := by
  have hgen := R_158Ideal_gen ((2 : ℤ) ^ n) ((2 : ℤ) ^ n) (tp_pos n)
  have heq : pe (n + 1) * X ((3 : ℤ) * 2 ^ n)
      = (∏ i ∈ Finset.range n, X ((2 : ℤ) ^ i))
        * (X ((2 : ℤ) ^ n) * X ((2 : ℤ) ^ n + 2 ^ n) * X ((2 : ℤ) ^ n + 2 * 2 ^ n)) := by
    rw [pe, Finset.prod_range_succ, Finset.prod_range_succ,
      show ((2 : ℤ) ^ (n + 1)) = 2 ^ n + 2 ^ n by ring,
      show ((3 : ℤ) * 2 ^ n) = 2 ^ n + 2 * 2 ^ n by ring]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ hgen

/-- `pₙ x_{3·2ⁿ} ≠ 0`: its index set is `Pow2Set n`, which is progression-free. -/
theorem pe_mul_notMem (n : ℕ) : pe n * X ((3 : ℤ) * 2 ^ n) ∉ R_158Ideal := by
  have heq : pe n * X ((3 : ℤ) * 2 ^ n)
      = monomial (pexp n + Finsupp.single ((3 : ℤ) * 2 ^ n) 1) 1 := by
    rw [pe_eq, X, monomial_mul_monomial, mul_one]
  rw [heq]
  refine notMem_R_158Ideal_of_progressionFree _ 1 one_ne_zero (Pow2Set n) ?_
    (pow2Set_progressionFree n)
  intro i hi
  by_contra hnot
  refine hi ?_
  have h1 : (pexp n) i = 0 := by
    rw [pexp, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finsupp.single_apply, ite_eq_right]
    intro he
    exact absurd (Or.inl ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), he.symm⟩) hnot
  have h2 : (Finsupp.single ((3 : ℤ) * 2 ^ n) 1 : ℤ →₀ ℕ) i = 0 := by
    rw [Finsupp.single_apply, ite_eq_right]
    intro he
    exact absurd (Or.inr he.symm) hnot
  rw [Finsupp.add_apply, h1, h2, add_zero]

/-! ### `pₙ` and `aₙ = x_{3·2ⁿ}` in `T` -/

/-- `pₙ ∈ T`. -/
noncomputable def pT (n : ℕ) : R_158 := R_158.mk (pe n)

/-- `aₙ₊₁ = x_{3·2ⁿ} ∈ T`. -/
noncomputable def qT (n : ℕ) : R_158 := R_158.x ((3 : ℤ) * 2 ^ n)

theorem pT_succ (n : ℕ) : pT (n + 1) = pT n * R_158.x ((2 : ℤ) ^ (n + 1)) := by
  rw [pT, pT, R_158.x, ← map_mul, pe, Finset.prod_range_succ, ← pe]

theorem qT_mul_pT_succ (n : ℕ) : qT n * pT (n + 1) = 0 := by
  rw [qT, pT, R_158.x, ← map_mul, R_158.mk, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact pe_succ_mul_mem n

theorem qT_mul_pT_ne_zero (n : ℕ) : qT n * pT n ≠ 0 := by
  rw [qT, pT, R_158.x, ← map_mul, R_158.mk, Ne, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact pe_mul_notMem n

end R_148

end DartLean
