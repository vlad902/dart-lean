module

public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.Rings.R_112.Properties

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000112` (`ℚ⟨a, b⟩/(a²)`) is left and right primitive (`PROP_000074`)

DaRT's recorded argument goes through the free subalgebra `F = ℚ⟨b, ab⟩` and the primitivity of
free algebras (Bell–Pekcagliyan Thm 3.1).  The proof here avoids `F` altogether: it is the
`R_166` argument (`DartLean/Slop/Rings/R_166/Properties.lean`) run directly in `R_112`, with the zero
divisors of `R_112` dodged by *sandwiching*.

Enumerate `R_112 ∖ {0} = {r₀, r₁, …}` (`R_112` is countable) and put
`wₙ = b · rₙ · (b a bⁿ⁺¹)`, `L = ∑ₙ R(1 - wₙ)`.

* `1 ∉ L` (`one_notMem_span`): if `1 = ∑_{n ∈ F} cₙ(1 - wₙ)` with all `cₙ ≠ 0`, compare
  components of top degree `D = max (deg cₙ + deg rₙ + n + 4)` for the word-length grading
  `R_112.psi`.  Only the terms attaining the maximum contribute, giving
  `∑ₙ (top cₙ) b (top rₙ) b a · bⁿ⁺¹ = 0`.  The elements `sₙ = (top cₙ) b (top rₙ) b a` lie in
  `R a`, and `∑ sₙ bⁿ⁺¹ = 0` with `sₙ ∈ R a` forces every `sₙ = 0` (`sum_mul_b_pow_eq_zero`, from
  `R a ∩ R b = 0` and the right regularity of `b`).  But `g b r b a ≠ 0` for `g, r ≠ 0`
  (`mul_b_mul_mul_b_mul_a_ne_zero`: `b r b a` is right regular because `a · (b r b a) ≠ 0`).
* Any maximal left ideal `M ⊇ L` has zero core: if `r = rₙ ≠ 0` had `r R ⊆ M`, then
  `wₙ = b (rₙ · b a bⁿ⁺¹) ∈ M`, and `1 - wₙ ∈ M`, so `1 ∈ M`.

The right side follows by word reversal `R_112.revEquiv`. -/

namespace R_112

open R_112 R_112

/-- **Independence of the tails `bⁿ⁺¹` over `R a`**: if every `s n` lies in `R a` and
`∑_{n < N} s n · bⁿ⁺¹ = 0`, then every `s n` with `n < N` vanishes. -/
theorem sum_mul_b_pow_eq_zero : ∀ (N : ℕ) (s : ℕ → R_112), (∀ n, ∃ t, s n = t * a) →
    ∑ n ∈ Finset.range N, s n * b ^ (n + 1) = 0 → ∀ n < N, s n = 0 := by
  intro N
  induction N with
  | zero => intro s _ _ n hn; omega
  | succ N ih =>
    intro s hs hsum
    set T : R_112 := ∑ n ∈ Finset.range N, s (n + 1) * b ^ n with hT
    have hsplit : (T * b + s 0) * b = 0 := by
      rw [Finset.sum_range_succ'] at hsum
      rw [← hsum, hT, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => ?_
        simp only [pow_succ, mul_assoc]
      · rw [zero_add, pow_one]
    have h1 : T * b + s 0 = 0 := mul_b_eq_zero hsplit
    obtain ⟨t, ht⟩ := hs 0
    have h0 : s 0 = 0 := by
      rw [ht] at h1 ⊢
      exact mul_a_eq_zero_of_eq_mul_b (y := t) (z := -T) (by
        rw [neg_mul]; exact eq_neg_of_add_eq_zero_right h1)
    have hTb : T * b = 0 := by rwa [h0, add_zero] at h1
    have hT0 : T = 0 := mul_b_eq_zero hTb
    have ih' := ih (fun n => s (n + 1)) (fun n => hs (n + 1)) (by
      rw [← mul_b_eq_zero (y := ∑ n ∈ Finset.range N, s (n + 1) * b ^ (n + 1)) ?_]
      rw [Finset.sum_mul]
      have : T * b * b = 0 := by rw [hTb, zero_mul]
      rw [← this, hT, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [pow_succ, mul_assoc])
    intro n hn
    rcases n with _ | n
    · exact h0
    · exact ih' n (by omega)

/-- `g · b · r · b · a ≠ 0` for `g, r ≠ 0`: `x = b · (r · b · a)` has `a · x ≠ 0`, so it is right
regular. -/
theorem mul_b_mul_mul_b_mul_a_ne_zero {g r : R_112} (hg : g ≠ 0) (hr : r ≠ 0) :
    g * b * r * b * a ≠ 0 := by
  intro h
  have hx : a * (b * (r * b * a)) ≠ 0 := fun h' =>
    hr (mul_b_mul_a_eq_zero (a_mul_b_mul_eq_zero h'))
  exact hg (eq_zero_of_mul_eq_zero hx (by rw [← h]; noncomm_ring))

/-- The sandwich element `wₙ = b · r · (b a bⁿ⁺¹)`. -/
noncomputable def w (r : R_112) (n : ℕ) : R_112 := b * r * (b * a * b ^ (n + 1))

theorem psi_tail (n : ℕ) : psi (b * a * b ^ (n + 1)) = monomial (n + 3) (b * a * b ^ (n + 1)) := by
  have h := ((G_112_isHomog_b.mul (show G_112.IsHomog 1 a from psi_a)).mul
    (G_112_isHomog_b_pow (n + 1)))
  have e : 1 + 1 + (n + 1) = n + 3 := by omega
  rw [e] at h
  exact h

theorem psi_w (r : R_112) (n : ℕ) :
    psi (w r n) = monomial 1 b * psi r * monomial (n + 3) (b * a * b ^ (n + 1)) := by
  rw [w, map_mul, map_mul, psi_b, psi_tail]

theorem natDegree_psi_w_le (r : R_112) (n : ℕ) :
    (psi (w r n)).natDegree ≤ (psi r).natDegree + (n + 4) := by
  rw [psi_w]
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add (natDegree_mul_le) (natDegree_monomial_le _)).trans ?_
  have : (monomial 1 b : R_112[X]).natDegree ≤ 1 := natDegree_monomial_le b
  omega

theorem coeff_psi_w (r : R_112) (n : ℕ) :
    (psi (w r n)).coeff ((psi r).natDegree + (n + 4)) =
      b * (psi r).leadingCoeff * (b * a * b ^ (n + 1)) := by
  rw [psi_w, show (psi r).natDegree + (n + 4) = (psi r).natDegree + 1 + (n + 3) by omega,
    coeff_mul_monomial, coeff_monomial_mul, leadingCoeff]

theorem psi_ne_zero {y : R_112} (hy : y ≠ 0) : psi y ≠ 0 := fun h =>
  hy (by rw [← evalOne_psi y, h, map_zero])

/-- **The left ideal `∑ₙ R(1 - wₙ)` is proper.** -/
theorem one_notMem_span (r : ℕ → R_112) (hr : ∀ n, r n ≠ 0) :
    (1 : R_112) ∉ Ideal.span (Set.range fun n => 1 - w (r n) n) := by
  classical
  intro h1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  set F := c.support with hF
  have hsum : ∑ n ∈ F, c n * (1 - w (r n) n) = 1 := hc
  have hFne : F.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hFe
    rw [hFe, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hcne : ∀ n ∈ F, c n ≠ 0 := fun n hn => Finsupp.mem_support_iff.mp hn
  set e : ℕ → ℕ := fun n => (psi (c n)).natDegree + ((psi (r n)).natDegree + (n + 4)) with he
  obtain ⟨m, hmF, hmax⟩ := F.exists_max_image e hFne
  set D := e m with hD
  have hsplit : ∑ n ∈ F, c n - ∑ n ∈ F, c n * w (r n) n = 1 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub] using hsum
  have hcoeff := congrArg (fun z => (psi z).coeff D) hsplit
  simp only [map_sub, map_sum, coeff_sub, finsetSum_coeff, map_mul] at hcoeff
  have hA : ∑ n ∈ F, (psi (c n)).coeff D = 0 := Finset.sum_eq_zero fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by have := hmax n hn; simp only [he] at this; omega)
  set s : ℕ → R_112 := fun n => if n ∈ F ∧ e n = D then
      (psi (c n)).leadingCoeff * b * (psi (r n)).leadingCoeff * b * a else 0 with hs
  have hB : ∀ n ∈ F, (psi (c n) * psi (w (r n) n)).coeff D = s n * b ^ (n + 1) := by
    intro n hn
    by_cases heq : e n = D
    · rw [← heq, he, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_psi_w_le _ _),
        coeff_psi_w, hs]
      simp only [hn, heq, and_self, ite_true]
      rw [leadingCoeff]
      noncomm_ring
    · have hlt : (psi (c n) * psi (w (r n) n)).natDegree < D := by
        refine lt_of_le_of_lt natDegree_mul_le ?_
        have h1 := hmax n hn
        have h2 := natDegree_psi_w_le (r n) n
        have h3 : e n < D := lt_of_le_of_ne h1 heq
        simp only [he] at h3
        omega
      rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp only [hs, heq, and_false, ite_false, zero_mul]
  have h1D : (psi 1).coeff D = 0 := by
    rw [map_one, coeff_one]
    simp only [ite_eq_right_iff]
    intro h
    simp only [hD, he] at h
    omega
  rw [hA, Finset.sum_congr rfl hB, h1D, zero_sub, neg_eq_zero] at hcoeff
  -- Pass from the sum over `F` to a sum over a range.
  set N := F.sup id + 1 with hN
  have hFN : F ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hsumN : ∑ n ∈ Finset.range N, s n * b ^ (n + 1) = 0 := by
    rw [← Finset.sum_subset hFN (fun n _ hnF => by simp [hs, hnF]), hcoeff]
  have hsRa : ∀ n, ∃ t, s n = t * a := fun n => by
    by_cases h : n ∈ F ∧ e n = D
    · exact ⟨(psi (c n)).leadingCoeff * b * (psi (r n)).leadingCoeff * b, by
        simp only [hs, h, and_self, ite_true]⟩
    · exact ⟨0, by simp [hs, h]⟩
  have hm0 := sum_mul_b_pow_eq_zero N s hsRa hsumN m (Finset.mem_range.mp (hFN hmF))
  simp only [hs, hmF, true_and, ← hD, ite_true] at hm0
  exact mul_b_mul_mul_b_mul_a_ne_zero
    (leadingCoeff_ne_zero.mpr (psi_ne_zero (hcne m hmF)))
    (leadingCoeff_ne_zero.mpr (psi_ne_zero (hr m))) hm0

end R_112

/-- **`RING_000112` is left primitive.** -/
@[dart_ring_property]
theorem P_74_left_R_112 : P_74.left R_112 := by
  have : Countable R_112 := P_149_R_112
  have : Nonempty {z : R_112 // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨r, hr⟩ := exists_surjective_nat {z : R_112 // z ≠ 0}
  set L : Ideal R_112 :=
    Ideal.span (Set.range fun n => 1 - R_112.w (r n : R_112) n) with hL
  have hLtop : L ≠ ⊤ := fun htop =>
    R_112.one_notMem_span (fun n => (r n : R_112)) (fun n => (r n).property) (by
      rw [← hL, htop]; exact Submodule.mem_top)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hLtop
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hM fun x hx => ?_
  obtain ⟨n, hn⟩ := hr ⟨x, hx⟩
  have hrn : (r n : R_112) = x := congrArg Subtype.val hn
  refine ⟨R_112.b * R_112.a * R_112.b ^ (n + 1), fun hk => ?_⟩
  have hw : R_112.w (r n : R_112) n ∈ M := by
    have := M.smul_mem R_112.b hk
    rw [smul_eq_mul, ← mul_assoc, ← hrn] at this
    exact this
  have h1 : 1 - R_112.w (r n : R_112) n ∈ M := hLM (Ideal.subset_span ⟨n, rfl⟩)
  have : (1 : R_112) ∈ M := by
    have := add_mem h1 hw
    rwa [sub_add_cancel] at this
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)

/-- **`RING_000112` is right primitive** (DaRT `has:3:74`), by word reversal. -/
@[dart_ring_property]
theorem P_74_right_R_112 : P_74.right R_112 :=
  P_74.well_defined R_112.revEquiv P_74_left_R_112

end DartLean
