module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Rings.R_94.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-- A squarefree monomial, as an exponent vector: the indicator of a finite set of variables. -/
theorem R_94_sum_single_apply (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, Finsupp.single j (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
  classical
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

/-- The product of the variables indexed by `s` is the squarefree monomial on `s`. -/
theorem R_94_prod_X (s : Finset ℕ) :
    (∏ i ∈ s, (X i : S_94)) = monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        show (X a : S_94) = monomial (Finsupp.single a 1) 1 by
          rw [← X_pow_eq_monomial, pow_one],
        monomial_mul_monomial, mul_one]

/-- **The key nonvanishing**: if every pair `i < j` drawn from `s` has `j ≤ 2i`, the squarefree
monomial `∏_{i ∈ s} xᵢ` survives in `R_94`. -/
theorem R_94_prod_X_notMem (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ¬ (2 * (i + 1) ≤ j + 1)) : (∏ i ∈ s, (X i : S_94)) ∉ I_94 := by
  classical
  rw [R_94_prod_X, mem_I_94]
  intro hall
  set d : ℕ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1 with hd
  have hsupp : d ∈ (monomial d (1 : ℚ)).support := by
    simp [MvPolynomial.support_monomial]
  obtain ⟨e, he, hle⟩ := hall d hsupp
  have hd_le : ∀ i, d i ≤ 1 := by
    intro i
    rw [hd, R_94_sum_single_apply]
    split <;> omega
  have hd_mem : ∀ i, d i ≠ 0 → i ∈ s := by
    intro i hi
    rw [hd, R_94_sum_single_apply] at hi
    by_contra hcon
    rw [ite_eq_right hcon] at hi
    exact hi rfl
  rw [Finsupp.le_def] at hle
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have := hle i
    rw [Finsupp.single_eq_same] at this
    exact absurd (le_trans this (hd_le i)) (by omega)
  · have hi := hle i
    have hj := hle j
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hi hj
    have hi' : 1 ≤ d i := le_trans (by omega) hi
    have hj' : 1 ≤ d j := le_trans (by omega) hj
    exact h i (hd_mem i (by omega)) j (hd_mem j (by omega)) hij

/-- Each variable lies in the Jacobson radical of `R_94` (it is nilpotent, and `R_94` is
commutative). -/
theorem R_94_X_mem_jacobson (i : ℕ) : π_94 (X i) ∈ Ring.jacobson R_94 :=
  PiNilIndex.mem_jacobson_of_isNilpotent (isNilpotent_of_φ_94_eq_zero (by simp))

/-- A product of `|s|` variables lies in `J(R_94)^{|s|}`. -/
theorem R_94_prod_mem_pow (s : Finset ℕ) :
    (∏ i ∈ s, π_94 (X i)) ∈ Ring.jacobson R_94 ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Submodule.pow_succ,
        show π_94 (X a) * ∏ i ∈ s, π_94 (X i) = (∏ i ∈ s, π_94 (X i)) * π_94 (X a) from
          mul_comm _ _]
      exact Ideal.mul_mem_mul ih (R_94_X_mem_jacobson a)

/-- **DART records `PROP_000021` (nilpotent radical) as false for `RING_000094`**, the perfect
ring that is not semiprimary.

DART's reason, verbatim: *"The radical is not nilpotent.  `x_n x_{n+1} … x_{2n-1}` is nonzero for
any `n`."*  For each `k` the `k` variables `x_k, …, x_{2k-1}` have every pair `i < j` satisfying
`j ≤ 2i`, so none of the defining monomials `xᵢxⱼ (j ≥ 2i)` divides their product; the product is
therefore a nonzero element of `J(R_94)^k`. -/
@[dart_ring_property]
theorem not_P_21_R_94 : ¬ P_21 R_94 := by
  refine RadicalShape.not_P_21_of_forall_pow_ne_bot fun k hk => ?_
  classical
  set s : Finset ℕ := Finset.Ico k (2 * k) with hs
  have hcard : s.card = k := by
    rw [hs, Nat.card_Ico]
    omega
  have hmem : (∏ i ∈ s, π_94 (X i)) ∈ Ring.jacobson R_94 ^ k := by
    have := R_94_prod_mem_pow s
    rwa [hcard] at this
  rw [hk, Ideal.mem_bot] at hmem
  have hprod : π_94 (∏ i ∈ s, (X i : S_94)) = ∏ i ∈ s, π_94 (X i) := map_prod _ _ _
  refine R_94_prod_X_notMem s ?_ (π_94_eq_zero_iff.mp (by rw [hprod, hmem]))
  intro i hi j hj
  rw [hs, Finset.mem_Ico] at hi hj
  omega

end DartLean
