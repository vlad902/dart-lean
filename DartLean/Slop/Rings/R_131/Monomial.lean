module

public import DartLean.Slop.Rings.R_131.Def

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

/-! # `T = ℚ[{xᵢ², xᵢ³}]` is exactly the span of the monomials with no exponent `1`

`Def.lean` proves the easy inclusion `T ⊆ noExpOne` (`T_131_le_noExpOne`, by
`Algebra.adjoin_le`).  This file proves the converse, giving the **monomial description of `T`**

`T = noExpOne = span_ℚ {x^m : ∀ i, mᵢ ≠ 1}`

— the description that gates the identification of the primes `pᵢ = (xᵢ², xᵢ³)T`, the quotients
`T/pᵢ`, and hence `PROP_000064` / `PROP_000133` / `PROP_000142` for `RING_000131`.

The content is the numerical-semigroup fact that every `n ≠ 1` is `2a + 3b`
(`exists_two_mul_add_three_mul`), plus a monomial decomposition. -/

/-- Every natural number other than `1` lies in the numerical semigroup `⟨2, 3⟩`. -/
theorem exists_two_mul_add_three_mul {n : ℕ} (hn : n ≠ 1) : ∃ a b : ℕ, n = 2 * a + 3 * b := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, 0, by omega⟩
  · exact ⟨k - 1, 1, by omega⟩

/-- `xᵢⁿ ∈ T` for every `n ≠ 1`. -/
theorem X_pow_mem_T131sub (i : ℕ) {n : ℕ} (hn : n ≠ 1) :
    (X i : MvPolynomial ℕ ℚ) ^ n ∈ T131sub := by
  obtain ⟨a, b, rfl⟩ := exists_two_mul_add_three_mul hn
  rw [pow_add, pow_mul, pow_mul]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_pow_mem_T_131 i).1 a)
    (Subalgebra.pow_mem _ (X_pow_mem_T_131 i).2 b)

/-- Every monomial whose exponents avoid `1` lies in `T`. -/
theorem monomial_mem_T131sub {d : ℕ →₀ ℕ} (hd : ∀ i, d i ≠ 1) (c : ℚ) :
    (monomial d c : MvPolynomial ℕ ℚ) ∈ T131sub := by
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (T131sub.algebraMap_mem c) ?_
  rw [Finsupp.prod]
  exact Subalgebra.prod_mem _ fun i _ => X_pow_mem_T131sub i (hd i)

/-- **The reverse inclusion**: a polynomial none of whose monomials uses a variable to the first
power lies in `T = ℚ[{xᵢ², xᵢ³}]`. -/
theorem noExpOne_le_T131sub : noExpOne ≤ T131sub := by
  intro f hf
  rw [mem_noExpOne] at hf
  have hsum : f = ∑ d ∈ f.support, (monomial d (f.coeff d) : MvPolynomial ℕ ℚ) := f.as_sum
  rw [hsum]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  refine monomial_mem_T131sub (fun i => ?_) _
  exact hf d hd i

/-- **`T = ℚ[{xᵢ², xᵢ³}]` is the monomial subalgebra `span_ℚ {x^m : ∀ i, mᵢ ≠ 1}`**. -/
theorem T131sub_eq_noExpOne : T131sub = noExpOne :=
  le_antisymm T_131_le_noExpOne noExpOne_le_T131sub

/-- Membership in `T`, spelled out on coefficients. -/
theorem mem_T131sub_iff {f : MvPolynomial ℕ ℚ} :
    f ∈ T131sub ↔ ∀ m ∈ f.support, ∀ i, m i ≠ 1 := by
  rw [T131sub_eq_noExpOne, mem_noExpOne]

end R_131

end DartLean
