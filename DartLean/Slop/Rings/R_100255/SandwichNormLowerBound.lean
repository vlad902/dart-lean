module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # A norm-based lower bound on sandwich length

`MP_6 P_16` (arbitrary products of fully idempotent rings) is equivalent to an absolute bound on
the *sandwich length* `N(a)`, the least `n` with `a = ∑_{k<n} x_k a r_k a z_k`
(`DartLean/Slop/RingProperties/P_16/Meta.lean`, `MP_6_P_16_iff_uniformSandwichBound`).

This file proves the analytic engine that bounds `N(a)` from below in a complete normed ring.
Split `a = aP + (a - aP)` along an idempotent `P` commuting with `a`. In each sandwich, the part
where both copies of `a` are replaced by the small piece `a - aP` has norm
`≤ ‖x‖‖r‖‖z‖‖a - aP‖²`. If an idempotent `q` sees `a` as a scalar `λ` (`q a q = λ q`) and
`λ⁻¹ ‖q‖² ∑‖x‖‖r‖‖z‖ ‖a - aP‖² < 1`, then the remaining `2N` summands, each of which factors
through `P`, generate `q` after inverting a unit. So `q` is a sum of `2N` terms `α P β`, which is
`q ≾ P^{⊕2N}` in Murray–von Neumann terms (`mem_nTermSpan_of_sandwich`).

Applied to `a = p₀ + ∑ λ^{J_i} q_i` with `J_i` growing super-exponentially, this forces
`q_{i+1} ≾ (p₀ + q₁ + ⋯ + q_i)^{⊕2N}` for all large `i`. A trace that sees `q_{i+1}` as more than
`2N` times `p₀ + ⋯ + q_i` then gives `N(a) > N`. -/

namespace DartLean

/-- `nTermSpan m P`: the elements that are a sum of `m` terms `α * P * β`. For idempotent `P` and
idempotent `x`, membership is Murray–von Neumann subequivalence `x ≾ P^{⊕m}`. -/
def nTermSpan {A : Type*} [Ring A] (m : ℕ) (P : A) : Set A :=
  {x | ∃ α β : Fin m → A, x = ∑ k, α k * P * β k}

section

variable {𝕜 : Type*} [NormedField 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  [HasSummableGeomSeries A]

/-- **Norm lower bound on sandwich length.** Let `a = ∑_{k<N} x_k a r_k a z_k` in a normed
algebra with summable geometric series (e.g. a Banach algebra). Let `P` be an element commuting
with `a`, and let `q` be an idempotent with `q a q = λ • q` for a nonzero scalar `λ`. If
`‖λ⁻¹‖ ‖q‖² (∑‖x_k‖‖r_k‖‖z_k‖) ‖a - aP‖² < 1`, then `q` is a sum of `N + N` terms `α P β`. -/
theorem mem_nTermSpan_of_sandwich {N : ℕ} {a P q : A} {x r z : Fin N → A}
    (ha : a = ∑ k, x k * a * r k * a * z k) (hPa : a * P = P * a)
    (hq : IsIdempotentElem q) {c : 𝕜} (hc : c ≠ 0) (hqa : q * a * q = c • q)
    (hsmall : ‖c⁻¹‖ * ‖q‖ ^ 2 * (∑ k, ‖x k‖ * ‖r k‖ * ‖z k‖) * ‖a - a * P‖ ^ 2 < 1) :
    q ∈ nTermSpan (N + N) P := by
  set al := a - a * P with hal
  -- the high/low splitting of each sandwich
  set Y : A := ∑ k, (x k * (a * P) * r k * a * z k + x k * al * r k * (a * P) * z k) with hY
  set L : A := ∑ k, x k * al * r k * al * z k with hL
  have hsplit : a = Y + L := by
    conv_lhs => rw [ha]
    rw [hY, hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : x k * a * r k * a * z k =
        x k * (a * P) * r k * a * z k + x k * al * r k * a * z k := by
      rw [hal]; noncomm_ring
    have h3 : x k * al * r k * a * z k =
        x k * al * r k * (a * P) * z k + x k * al * r k * al * z k := by
      rw [hal]; noncomm_ring
    rw [h2, h3]; abel
  -- norm of the low–low part
  have hLnorm : ‖L‖ ≤ (∑ k, ‖x k‖ * ‖r k‖ * ‖z k‖) * ‖al‖ ^ 2 := by
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    calc ‖x k * al * r k * al * z k‖ ≤ ‖x k‖ * ‖al‖ * ‖r k‖ * ‖al‖ * ‖z k‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ = ‖x k‖ * ‖r k‖ * ‖z k‖ * ‖al‖ ^ 2 := by ring
  -- the perturbation `t = c⁻¹ • q L q` is small
  set t : A := c⁻¹ • (q * L * q) with ht
  have htnorm : ‖t‖ < 1 := by
    rw [ht]
    calc ‖c⁻¹ • (q * L * q)‖ ≤ ‖c⁻¹‖ * (‖q‖ * ‖L‖ * ‖q‖) := by
          refine (norm_smul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ = ‖c⁻¹‖ * ‖q‖ ^ 2 * ‖L‖ := by ring
      _ ≤ ‖c⁻¹‖ * ‖q‖ ^ 2 * ((∑ k, ‖x k‖ * ‖r k‖ * ‖z k‖) * ‖al‖ ^ 2) := by gcongr
      _ < 1 := by rw [← mul_assoc]; exact hsmall
  obtain ⟨w, hw⟩ : ∃ w : A, (1 - t) * w = 1 :=
    ⟨↑(Units.oneSub t htnorm)⁻¹, (Units.oneSub t htnorm).mul_inv⟩
  -- `c⁻¹ • q Y q = q - t`, and `q (1 - t) = q - t`
  have hqYq : c⁻¹ • (q * Y * q) = q - t := by
    have : q * a * q = q * Y * q + q * L * q := by rw [hsplit]; noncomm_ring
    rw [hqa] at this
    rw [ht, show q * Y * q = c • q - q * L * q by rw [this]; abel, smul_sub, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hqt : q * t = t := by
    rw [ht, mul_smul_comm, ← mul_assoc, ← mul_assoc, hq.eq]
  have key : q = c⁻¹ • (q * Y * q) * (w * q) := by
    rw [hqYq]
    have : q - t = q * (1 - t) := by rw [mul_sub, mul_one, hqt]
    rw [this, mul_assoc, ← mul_assoc (1 - t), hw, one_mul, hq.eq]
  -- expand `Y` into `N + N` terms `α P β`
  refine ⟨Fin.append (fun k => q * x k * a) (fun k => q * x k * al * r k),
    Fin.append (fun k => c⁻¹ • (r k * a * z k * q * (w * q)))
      (fun k => c⁻¹ • (a * z k * q * (w * q))), ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [key]
  rw [hY, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  have hPa' : ∀ y : A, a * (P * y) = P * (a * y) := fun y => by
    rw [← mul_assoc, hPa, mul_assoc]
  simp only [mul_assoc, hPa', add_mul, mul_add]

/-- **Levels argument.** Let `a` have "levels" `q (i+1)` seen as `c^(i+1)` (`‖c‖ < 1`), with `P i`
commuting with `a` and `‖a - a * P i‖ ≤ B ‖c‖^(i+1)` (everything above level `i` is small). If for
infinitely many `i` the idempotent `q (i+1)` is *not* a sum of `N + N` terms `α * P i * β`, then
`a` is not a sum of `N` sandwiches `x a r a z`. -/
theorem not_sandwich_of_levels {N : ℕ} {a : A} {P q : ℕ → A} {c : 𝕜} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) {B : ℝ} (hq : ∀ i, IsIdempotentElem (q i)) (hqn : ∀ i, ‖q i‖ ≤ B)
    (hqa : ∀ i, q (i + 1) * a * q (i + 1) = c ^ (i + 1) • q (i + 1))
    (hPa : ∀ i, a * P i = P i * a) (hlow : ∀ i, ‖a - a * P i‖ ≤ B * ‖c‖ ^ (i + 1))
    (hbad : ∀ i₀, ∃ i ≥ i₀, q (i + 1) ∉ nTermSpan (N + N) (P i)) :
    ¬ ∃ x r z : Fin N → A, a = ∑ k, x k * a * r k * a * z k := by
  rintro ⟨x, r, z, ha⟩
  set C : ℝ := ∑ k, ‖x k‖ * ‖r k‖ * ‖z k‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hqn 0)
  have hlim : Filter.Tendsto (fun n : ℕ => B ^ 4 * C * ‖c‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc1).const_mul (B ^ 4 * C)
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨i, hi, hbadi⟩ := hbad i₀
  apply hbadi
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  refine mem_nTermSpan_of_sandwich ha (hPa i) (hq (i + 1)) (pow_ne_zero _ hc0) (hqa i) ?_
  rw [← hC]
  have hnorm : ‖(c ^ (i + 1))⁻¹‖ = (‖c‖ ^ (i + 1))⁻¹ := by rw [norm_inv, norm_pow]
  rw [hnorm]
  have hpow : 0 < ‖c‖ ^ (i + 1) := pow_pos hcpos _
  calc (‖c‖ ^ (i + 1))⁻¹ * ‖q (i + 1)‖ ^ 2 * C * ‖a - a * P i‖ ^ 2
      ≤ (‖c‖ ^ (i + 1))⁻¹ * B ^ 2 * C * (B * ‖c‖ ^ (i + 1)) ^ 2 := by
        gcongr
        · exact hqn _
        · exact hlow i
    _ = B ^ 4 * C * ‖c‖ ^ (i + 1) := by field_simp
    _ < 1 := hi₀ (i + 1) (by omega)

/-- **The level element.** For mutually orthogonal idempotents `q i` of norm `≤ B` in a Banach
algebra and a scalar `‖c‖ < 1`, the element `a = ∑ c^i • q i` is not a sum of `N` sandwiches as
soon as, for infinitely many `i`, `q (i+1)` is not a sum of `N + N` terms `α (q 0 + ⋯ + q i) β`. -/
theorem not_sandwich_levelElement [CompleteSpace A] {N : ℕ} {q : ℕ → A} {c : 𝕜} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) {B : ℝ} (hq : ∀ i, IsIdempotentElem (q i)) (hqn : ∀ i, ‖q i‖ ≤ B)
    (horth : ∀ i j, i ≠ j → q i * q j = 0)
    (hbad : ∀ i₀, ∃ i ≥ i₀, q (i + 1) ∉ nTermSpan (N + N) (∑ j ∈ Finset.range (i + 1), q j)) :
    ¬ ∃ x r z : Fin N → A,
      (∑' i, c ^ i • q i) = ∑ k, x k * (∑' i, c ^ i • q i) * r k * (∑' i, c ^ i • q i) * z k := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hqn 0)
  have hsum : Summable fun i => c ^ i • q i := by
    refine Summable.of_norm_bounded (g := fun i => B * ‖c‖ ^ i)
      ((summable_geometric_of_lt_one (norm_nonneg c) hc1).mul_left B) fun i => ?_
    calc ‖c ^ i • q i‖ ≤ ‖c ^ i‖ * ‖q i‖ := norm_smul_le _ _
      _ ≤ ‖c‖ ^ i * B := by rw [norm_pow]; gcongr; exact hqn i
      _ = B * ‖c‖ ^ i := mul_comm _ _
  set a := ∑' i, c ^ i • q i with ha
  -- multiplying by an idempotent `q m` picks out one level
  have hmul : ∀ m, q m * a = c ^ m • q m ∧ a * q m = c ^ m • q m := by
    intro m
    have hl : q m * a = ∑' i, q m * (c ^ i • q i) := by
      rw [ha]; exact (hsum.tsum_mul_left (q m)).symm
    have hr : a * q m = ∑' i, (c ^ i • q i) * q m := by
      rw [ha]; exact (hsum.tsum_mul_right (q m)).symm
    have hl' : (∑' i, q m * (c ^ i • q i)) = c ^ m • q m := by
      rw [tsum_eq_single m]
      · rw [mul_smul_comm, (hq m).eq]
      · intro i hi; rw [mul_smul_comm, horth m i (Ne.symm hi), smul_zero]
    have hr' : (∑' i, (c ^ i • q i) * q m) = c ^ m • q m := by
      rw [tsum_eq_single m]
      · rw [smul_mul_assoc, (hq m).eq]
      · intro i hi; rw [smul_mul_assoc, horth i m hi, smul_zero]
    exact ⟨hl.trans hl', hr.trans hr'⟩
  set P : ℕ → A := fun i => ∑ j ∈ Finset.range (i + 1), q j with hP
  have hPa : ∀ i, a * P i = P i * a := by
    intro i
    simp only [hP, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => ((hmul j).2).trans ((hmul j).1).symm
  have hlow : ∀ i, ‖a - a * P i‖ ≤ (B / (1 - ‖c‖)) * ‖c‖ ^ (i + 1) := by
    intro i
    have haP : a * P i = ∑ j ∈ Finset.range (i + 1), c ^ j • q j := by
      simp only [hP, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (hmul j).2
    have hsplit : a - a * P i = ∑' j, c ^ (j + (i + 1)) • q (j + (i + 1)) := by
      rw [haP, ha, ← hsum.sum_add_tsum_nat_add (i + 1)]
      abel
    rw [hsplit]
    have hsum' : Summable fun j => B * ‖c‖ ^ (j + (i + 1)) := by
      simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using
        ((summable_geometric_of_lt_one (norm_nonneg c) hc1).mul_left (B * ‖c‖ ^ (i + 1)))
    calc ‖∑' j, c ^ (j + (i + 1)) • q (j + (i + 1))‖
        ≤ ∑' j, B * ‖c‖ ^ (j + (i + 1)) := by
          refine tsum_of_norm_bounded hsum'.hasSum fun j => ?_
          calc ‖c ^ (j + (i + 1)) • q (j + (i + 1))‖ ≤ ‖c ^ (j + (i + 1))‖ * ‖q (j + (i + 1))‖ :=
                norm_smul_le _ _
            _ ≤ ‖c‖ ^ (j + (i + 1)) * B := by rw [norm_pow]; gcongr; exact hqn _
            _ = B * ‖c‖ ^ (j + (i + 1)) := mul_comm _ _
      _ = (B / (1 - ‖c‖)) * ‖c‖ ^ (i + 1) := by
          have : (fun j => B * ‖c‖ ^ (j + (i + 1))) =
              fun j => (B * ‖c‖ ^ (i + 1)) * ‖c‖ ^ j := by
            funext j; rw [pow_add]; ring
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg c) hc1]
          ring
  have hB' : ∀ i, ‖q i‖ ≤ max B (B / (1 - ‖c‖)) := fun i => (hqn i).trans (le_max_left _ _)
  refine not_sandwich_of_levels (P := P) hc0 hc1 hq hB' (fun i => ?_) hPa (fun i => ?_) hbad
  · rw [(hmul (i + 1)).1, smul_mul_assoc, (hq (i + 1)).eq]
  · exact (hlow i).trans (by gcongr; exact le_max_right _ _)

end

end DartLean
