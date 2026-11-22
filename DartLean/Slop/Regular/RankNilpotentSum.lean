module

public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Regular.RankFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Rank-convergent sums of nilpotents are not strongly π-regular

**Generic lemma** (`RankNilpotentSum.not_P_45_of_blocks`).  Let `N` be a rank function on a ring
`R` that is complete in the `N`-metric `d(x, y) = N (x - y)`.  Suppose `e₀, e₁, …` are pairwise
orthogonal idempotents and `b j = e j · b j = b j · e j` are nilpotents whose nilpotency indices
are unbounded (`∀ n, ∃ j, b j ^ n ≠ 0`).  Then `R` is not strongly π-regular (`¬ P_45 R`).

Proof.  `Σ_{j<J} N (e j) = N (Σ_{j<J} e j) ≤ 1`, so `N (b j) ≤ N (e j)` is summable and the
partial sums `Σ_{j<J} b j` are `N`-Cauchy; let `a` be their limit.  On partial sums
`e j · Σ_{i<J} b i = b j` (orthogonality), and left multiplication by `e j` is `N`-contractive,
so `e j · a = b j`, whence `e j · aᵐ⁺¹ = b jᵐ⁺¹`.  If `aⁿ = aⁿ⁺¹ y` (`n > 0`) then
left multiplication by `e j` gives `b jⁿ = b jⁿ⁺¹ y`, so `b jⁿ = b jⁿ⁺ᵏ yᵏ = 0` for large `k`,
contradicting `b jⁿ ≠ 0` for a suitable `j`.  (No rank computation of powers is needed: the
dense subring of the examples is strongly π-regular, so the completeness is essential.)

**Nilpotent chains** (`RankNilpotentSum.chain_*`).  Given "matrix-unit-like" elements
`p s, w t` with `p s · w t = δ_{st} w t` (`t < L`) and `w t · p (t+1) = w t`, the sum
`b = Σ_{t<L} w t` satisfies `b^(L+1) = 0` and `b^L ≠ 0` as soon as the ordered product
`w 0 ⋯ w (L-1)` is nonzero.  Used for both `RING_000161` (matrix units) and `RING_000162`
(partial isometries between equivalent projections).
-/

namespace DartLean

namespace RankNilpotentSum

variable {R : Type*} [Ring R]

/-! ## Nilpotent chains -/

/-- The ordered product `w s * w (s+1) * ⋯ * w (s+n-1)`. -/
def chainProd (w : ℕ → R) (s : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => chainProd w s n * w (s + n)

section Chain

variable {p w : ℕ → R} {L : ℕ}

theorem chain_p_mul_sum (hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0) (s : ℕ) :
    p s * ∑ t ∈ Finset.range L, w t = if s < L then w s else 0 := by
  rw [Finset.mul_sum]
  calc ∑ t ∈ Finset.range L, p s * w t = ∑ t ∈ Finset.range L, if s = t then w t else 0 :=
        Finset.sum_congr rfl fun t ht ↦ hpw s t (Finset.mem_range.mp ht)
    _ = _ := by simp

theorem chain_p_mul_pow (hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0)
    (hwp : ∀ t, t < L → w t * p (t + 1) = w t) (n s : ℕ) :
    p s * (∑ t ∈ Finset.range L, w t) ^ (n + 1) =
      if s + n + 1 ≤ L then chainProd w s (n + 1) else 0 := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, chain_p_mul_sum hpw]
    simp only [chainProd, one_mul, add_zero]
    by_cases h : s < L
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih]
    by_cases h : s + n + 1 ≤ L
    · rw [ite_eq_left h]
      have hlast : chainProd w s (n + 1) * p (s + n + 1) = chainProd w s (n + 1) := by
        change chainProd w s n * w (s + n) * p (s + n + 1) = chainProd w s n * w (s + n)
        rw [mul_assoc, hwp _ (by omega)]
      rw [← hlast, mul_assoc, chain_p_mul_sum hpw]
      by_cases h' : s + n + 1 < L
      · rw [ite_eq_left h', ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h', ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]

theorem chain_pow_eq_zero (hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0)
    (hwp : ∀ t, t < L → w t * p (t + 1) = w t) :
    (∑ t ∈ Finset.range L, w t) ^ (L + 1) = 0 := by
  have hb : (∑ s ∈ Finset.range (L + 1), p s) * ∑ t ∈ Finset.range L, w t =
      ∑ t ∈ Finset.range L, w t := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun s _ ↦ chain_p_mul_sum hpw s)]
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl L), add_zero]
    exact Finset.sum_congr rfl fun s hs ↦ ite_eq_left (Finset.mem_range.mp hs)
  calc (∑ t ∈ Finset.range L, w t) ^ (L + 1)
      = (∑ s ∈ Finset.range (L + 1), p s) * (∑ t ∈ Finset.range L, w t) ^ (L + 1) := by
        rw [pow_succ', ← mul_assoc, hb]
    _ = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [chain_p_mul_pow hpw hwp, ite_eq_right (by omega)]

theorem chain_pow_ne_zero (hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0)
    (hwp : ∀ t, t < L → w t * p (t + 1) = w t) (hL : 0 < L) (hW : chainProd w 0 L ≠ 0) :
    (∑ t ∈ Finset.range L, w t) ^ L ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  intro h
  have := chain_p_mul_pow hpw hwp n 0
  rw [h, mul_zero, ite_eq_left (by omega)] at this
  exact hW this.symm

theorem chain_isNilpotent (hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0)
    (hwp : ∀ t, t < L → w t * p (t + 1) = w t) :
    IsNilpotent (∑ t ∈ Finset.range L, w t) :=
  ⟨L + 1, chain_pow_eq_zero hpw hwp⟩

/-- If `b ^ L ≠ 0` then `b ^ n ≠ 0` for every `n ≤ L`. -/
theorem pow_ne_zero_of_le {b : R} {n L : ℕ} (hb : b ^ L ≠ 0) (h : n ≤ L) : b ^ n ≠ 0 := by
  intro h0
  apply hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, h0, zero_mul]

theorem chain_mul_sum_of_forall {e : R} (h : ∀ t, t < L → e * w t = w t) :
    e * ∑ t ∈ Finset.range L, w t = ∑ t ∈ Finset.range L, w t := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ h t (Finset.mem_range.mp ht)

theorem chain_sum_mul_of_forall {e : R} (h : ∀ t, t < L → w t * e = w t) :
    (∑ t ∈ Finset.range L, w t) * e = ∑ t ∈ Finset.range L, w t := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t ht ↦ h t (Finset.mem_range.mp ht)

end Chain

/-! ## The generic lemma -/

section Blocks

variable (N : PseudoRankFunction R) {e b : ℕ → R}

/-- Partial sums of orthogonal idempotents are idempotent and orthogonal to the later terms. -/
private theorem partial_sum_spec (he : ∀ j, e j * e j = e j)
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (J : ℕ) :
    IsIdempotentElem (∑ j ∈ Finset.range J, e j) ∧
      (∑ j ∈ Finset.range J, e j) * e J = 0 ∧ e J * ∑ j ∈ Finset.range J, e j = 0 := by
  have h1 : (∑ j ∈ Finset.range J, e j) * e J = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj ↦ ho j J (by simp at hj; omega)
  have h2 : e J * ∑ j ∈ Finset.range J, e j = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj ↦ ho J j (by simp at hj; omega)
  refine ⟨?_, h1, h2⟩
  induction J with
  | zero => simp [IsIdempotentElem]
  | succ J ih =>
    have h1' : (∑ j ∈ Finset.range J, e j) * e J = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj ↦ ho j J (by simp at hj; omega)
    have h2' : e J * ∑ j ∈ Finset.range J, e j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj ↦ ho J j (by simp at hj; omega)
    rw [Finset.sum_range_succ]
    exact (ih h1' h2').add (he J) (by rw [h1', h2', add_zero])

private theorem N_partial_sum (he : ∀ j, e j * e j = e j)
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (J : ℕ) :
    N (∑ j ∈ Finset.range J, e j) = ∑ j ∈ Finset.range J, N (e j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    obtain ⟨hidem, h1, h2⟩ := partial_sum_spec he ho J
    rw [Finset.sum_range_succ, Finset.sum_range_succ, N.add_of_orthogonal hidem (he J) h1 h2, ih]

theorem summable_N_of_orthogonal (he : ∀ j, e j * e j = e j)
    (ho : ∀ i j, i ≠ j → e i * e j = 0) : Summable fun j ↦ N (e j) :=
  summable_of_sum_range_le (fun j ↦ N.nonneg _) fun J ↦ by
    rw [← N_partial_sum N he ho]; exact N.le_one _

/-- **The generic lemma.** -/
theorem not_P_45_of_blocks (hN : N.IsRankFunction) (hc : N.IsNComplete)
    (he : ∀ j, e j * e j = e j) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (heb : ∀ j, e j * b j = b j) (hbe : ∀ j, b j * e j = b j)
    (hnil : ∀ j, IsNilpotent (b j)) (hne : ∀ n, ∃ j, b j ^ n ≠ 0) : ¬ P_45 R := by
  intro hP
  -- summability of `N (b j)`
  have hg : Summable fun j ↦ N (b j) :=
    (summable_N_of_orthogonal N he ho).of_nonneg_of_le (fun j ↦ N.nonneg _)
      fun j ↦ by conv_lhs => rw [← heb j]
                 exact N.mul_le_left _ _
  set s : ℕ → R := fun J ↦ ∑ j ∈ Finset.range J, b j with hs
  set G : ℕ → ℝ := fun J ↦ ∑ j ∈ Finset.range J, N (b j) with hG
  have hGc : CauchySeq G := hg.hasSum.tendsto_sum_nat.cauchySeq
  -- `N (s p - s q) ≤ |G p - G q|`
  have hle : ∀ p q, q ≤ p → N (s p - s q) ≤ G p - G q := by
    intro p q hqp
    simp only [hs, hG]
    rw [← Finset.sum_Ico_eq_sub _ hqp, ← Finset.sum_Ico_eq_sub _ hqp]
    exact Finset.le_sum_of_subadditive N (le_of_eq N.map_zero) N.add_le _ _
  have hcauchy : ∀ ε > 0, ∃ m, ∀ p ≥ m, ∀ q ≥ m, N (s p - s q) < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hGc ε hε
    refine ⟨m, fun p hp q hq ↦ ?_⟩
    have hd := hm p hp q hq
    rw [Real.dist_eq] at hd
    rcases le_total q p with h | h
    · exact lt_of_le_of_lt ((hle p q h).trans (le_abs_self _)) hd
    · rw [N.sub_comm]
      refine lt_of_le_of_lt ((hle q p h).trans (le_abs_self _)) ?_
      rwa [abs_sub_comm]
  obtain ⟨a, ha⟩ := hc s hcauchy
  -- `e j * a = b j`
  have hes : ∀ j J, j < J → e j * s J = b j := by
    intro j J hjJ
    simp only [hs]
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · exact heb j
    · intro i _ hij
      rw [← heb i, ← mul_assoc, ho j i (Ne.symm hij), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hjJ) h
  have hea : ∀ j, e j * a = b j := by
    intro j
    have h0 : N (e j * a - b j) ≤ 0 := by
      refine ge_of_tendsto ha (Filter.eventually_atTop.mpr ⟨j + 1, fun J hJ ↦ ?_⟩)
      rw [← hes j J (by omega), ← mul_sub, N.sub_comm]
      exact N.mul_le_right _ _
    exact sub_eq_zero.mp (hN _ (le_antisymm h0 (N.nonneg _)))
  -- `e j * a ^ (m + 1) = b j ^ (m + 1)`
  have hpow : ∀ j m, e j * a ^ (m + 1) = b j ^ (m + 1) := by
    intro j m
    induction m with
    | zero => rw [zero_add, pow_one, pow_one, hea]
    | succ m ih =>
      calc e j * a ^ (m + 1 + 1) = e j * a ^ (m + 1) * a := by rw [pow_succ, mul_assoc]
        _ = b j ^ m * (b j * e j * a) := by rw [ih, hbe j, pow_succ, mul_assoc]
        _ = b j ^ (m + 1 + 1) := by rw [mul_assoc, hea, ← mul_assoc, ← pow_succ, ← pow_succ]
  obtain ⟨n, y, hn, hy⟩ := hP a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := hne (n' + 1)
  have hb : b j ^ (n' + 1) = b j ^ (n' + 1 + 1) * y := by
    rw [← hpow, hy, ← mul_assoc, hpow]
  obtain ⟨m, hm⟩ := hnil j
  apply hj
  rw [P45.pow_eq_pow_add_mul_pow _ _ _ hb m, pow_eq_zero_of_le (by omega) hm, zero_mul]

end Blocks

end RankNilpotentSum

end DartLean
