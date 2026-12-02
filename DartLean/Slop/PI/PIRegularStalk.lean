module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The stalk lemma: a dense π-regular subring is everything

In a matrix-free form: let `Q` be a ring with an idempotent `e ≠ 0` that is *full* (`1 = Σₖ xₖ e
yₖ`) and whose corner `eQe` is a division ring (every nonzero
`z = eze` has a two-sided inverse in `eQe`); for `Q = Mₘ(E)` take `e = E₁₁`.  Let `B ⊆ Q` be a
subring that is π-regular and satisfies the **denominator identity**: for every finite family
`q₁,…,q_t ∈ Q`, `1 = Σ σₖ dₖ` for some `σₖ ∈ Q` and `dₖ ∈ B` with every `qⱼ dₖ ∈ B`.
Then `B = Q` (`PIRegularStalk.StalkHyp.mem`).

Columns are elements `v` with `v e = v`, rows elements `ψ` with `e ψ = ψ`.  The proof:
* `StalkHyp.dichotomy`: a set `W` of columns stable under `B` on the left and under `eQe` on the
  right either contains every column or is `0` (the denominator identity kills `W`).
* `StalkHyp.exists_mul_ne_zero`: for a nonzero row-side `φ` and a nonzero column `w`, some
  `c ∈ B` has `φ c w ≠ 0`.
* `B` contains a rank-one idempotent `ε = u ψ` with `ψ u = e`; π-regularity makes
  `Λ = {ψ c u : c ∈ B}` closed under inverses, and the denominator identity gives `Λ = eQe`.
* Then every `g ψ` (`g` a column) lies in `B`, and one more use of the denominator identity
  writes `1` as a sum of `(r σ x e) ψ · (u y d)` terms.
-/

@[expose] public section

namespace DartLean

namespace PIRegularStalk

open Finset

variable {Q : Type*} [Ring Q]

/-- The hypotheses of the stalk lemma: `e` is a full idempotent with division corner, and `B` is a
π-regular subring satisfying the denominator identity. -/
structure StalkHyp (B : Subring Q) (e : Q) {K : ℕ} (x y : Fin K → Q) : Prop where
  idem : IsIdempotentElem e
  ne_zero : e ≠ 0
  div : ∀ z, e * z * e = z → z ≠ 0 → ∃ w, e * w * e = w ∧ z * w = e ∧ w * z = e
  full : ∑ k, x k * e * y k = 1
  reg : ∀ b ∈ B, ∃ c ∈ B, ∃ j, 0 < j ∧ b ^ j * c * b ^ j = b ^ j
  den : ∀ (t : ℕ) (q : Fin t → Q), ∃ (N : ℕ) (σ d : Fin N → Q),
    (∀ k, d k ∈ B ∧ ∀ j, q j * d k ∈ B) ∧ ∑ k, σ k * d k = 1

namespace StalkHyp

variable {B : Subring Q} {e : Q} {K : ℕ} {x y : Fin K → Q} (h : StalkHyp B e x y)
include h

theorem expand_left (r : Q) : ∑ k, x k * e * (y k * r) = r := by
  simp only [← mul_assoc]
  rw [← sum_mul, h.full, one_mul]

theorem expand_right (r : Q) : ∑ k, r * x k * e * y k = r := by
  have := congrArg (r * ·) h.full
  simp only [mul_sum, mul_one] at this
  simpa only [mul_assoc] using this

theorem corner_mul_e {μ : Q} (hμ : e * μ * e = μ) : μ * e = μ := by
  rw [← hμ, mul_assoc, h.idem.eq]

theorem e_mul_corner {μ : Q} (hμ : e * μ * e = μ) : e * μ = μ := by
  rw [← hμ, ← mul_assoc, ← mul_assoc, h.idem.eq]

/-- Nonzero corner elements have nonzero powers. -/
theorem pow_succ_ne_zero {μ : Q} (hμ : e * μ * e = μ) (hμ0 : μ ≠ 0) (k : ℕ) :
    μ ^ (k + 1) ≠ 0 := by
  obtain ⟨w, -, hw, -⟩ := h.div μ hμ hμ0
  induction k with
  | zero => simpa using hμ0
  | succ k ih =>
    intro h0
    apply ih
    have : μ ^ (k + 1) * e = μ ^ (k + 1) := by
      rw [pow_succ, mul_assoc, h.corner_mul_e hμ]
    rw [← this, ← hw, ← mul_assoc, ← pow_succ, h0, zero_mul]

theorem corner_pow_succ {μ : Q} (hμ : e * μ * e = μ) (k : ℕ) :
    e * μ ^ (k + 1) * e = μ ^ (k + 1) := by
  have h1 : e * μ ^ (k + 1) = μ ^ (k + 1) := by
    rw [pow_succ', ← mul_assoc, h.e_mul_corner hμ]
  have h2 : μ ^ (k + 1) * e = μ ^ (k + 1) := by rw [pow_succ, mul_assoc, h.corner_mul_e hμ]
  rw [h1, h2]

/-- The denominator identity kills every `v` annihilated by the denominators. -/
theorem killed {t : ℕ} (q : Fin t → Q) (v : Q)
    (hv : ∀ d ∈ B, (∀ j, q j * d ∈ B) → d * v = 0) : v = 0 := by
  obtain ⟨N, σ, d, hd, h1⟩ := h.den t q
  calc v = (∑ k, σ k * d k) * v := by rw [h1, one_mul]
    _ = 0 := by
      rw [sum_mul]
      exact sum_eq_zero fun k _ => by rw [mul_assoc, hv _ (hd k).1 (hd k).2, mul_zero]

/-- **Dichotomy.** A set of columns stable under `B` on the left and under `eQe` on the right
which misses some column is zero. -/
theorem dichotomy (W : Set Q) (hWe : ∀ v ∈ W, v * e = v)
    (hWB : ∀ b ∈ B, ∀ v ∈ W, b * v ∈ W)
    (hWμ : ∀ v ∈ W, ∀ μ, e * μ * e = μ → v * μ ∈ W)
    {g : Q} (hg : g * e = g) (hgW : g ∉ W) : ∀ v ∈ W, v = 0 := by
  intro v hv
  refine h.killed (fun k => g * y k) v fun d hdB hqd => ?_
  rw [← h.expand_left (d * v)]
  refine sum_eq_zero fun k _ => ?_
  by_contra hne
  have hlam : e * (e * y k * d * v) * e = e * y k * d * v := by
    rw [show e * (e * y k * d * v) * e = (e * e) * y k * d * (v * e) by simp only [mul_assoc],
      h.idem.eq, hWe v hv]
  have hlam0 : e * y k * d * v ≠ 0 := by
    intro h0
    apply hne
    rw [show x k * e * (y k * (d * v)) = x k * (e * y k * d * v) by
      simp only [mul_assoc], h0, mul_zero]
  obtain ⟨μ, hμ, hlamμ, -⟩ := h.div _ hlam hlam0
  apply hgW
  have h1 : g * y k * d * v ∈ W := by
    simpa only [mul_assoc] using hWB _ (hqd k) v hv
  have h2 := hWμ _ h1 μ hμ
  rwa [show g * y k * d * v * μ = g * (e * y k * d * v * μ) by
    conv_lhs => rw [← hg]
    simp only [mul_assoc], hlamμ, hg] at h2

/-- A nonzero column times a nonzero row is nonzero. -/
theorem mul_ne_zero_of {u ψ : Q} (hu : u * e = u) (hψ : e * ψ = ψ) (hu0 : u ≠ 0)
    (hψ0 : ψ ≠ 0) : u * ψ ≠ 0 := by
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, e * ψ * x k * e ≠ 0 := by
    by_contra! hall
    apply hψ0
    rw [← h.expand_right ψ]
    refine sum_eq_zero fun k _ => ?_
    rw [← hψ, hall k (mem_univ _), zero_mul]
  have hν : e * (e * ψ * x k * e) * e = e * ψ * x k * e := by
    simp only [← mul_assoc, h.idem.eq]
    rw [mul_assoc _ e e, h.idem.eq]
  obtain ⟨μ, -, hνμ, -⟩ := h.div _ hν hk
  intro h0
  apply hu0
  rw [← hu, ← hνμ]
  simp only [← mul_assoc]
  rw [hu, h0]
  simp

/-- **Density.** For `φ ≠ 0` and a nonzero column `w`, some `c ∈ B` has `φ c w ≠ 0`. -/
theorem exists_mul_ne_zero {φ w : Q} (hw : w * e = w) (hw0 : w ≠ 0) (hφ0 : φ ≠ 0) :
    ∃ c ∈ B, φ * c * w ≠ 0 := by
  by_contra! H
  set W : Set Q := {v | v * e = v ∧ ∀ c ∈ B, φ * c * v = 0} with hWdef
  have hwW : w ∈ W := ⟨hw, H⟩
  by_cases hall : ∀ g, g * e = g → g ∈ W
  · apply hφ0
    rw [← h.expand_right φ]
    refine sum_eq_zero fun k _ => ?_
    have hg := hall (x k * e) (by rw [mul_assoc, h.idem.eq])
    have := hg.2 1 B.one_mem
    rw [mul_one, ← mul_assoc] at this
    rw [this, zero_mul]
  · push Not at hall
    obtain ⟨g, hg, hgW⟩ := hall
    refine hw0 (h.dichotomy W (fun v hv => hv.1) (fun b hb v hv => ⟨?_, fun c hc => ?_⟩)
      (fun v hv μ hμ => ⟨?_, fun c hc => ?_⟩) hg hgW w hwW)
    · rw [mul_assoc, hv.1]
    · rw [← mul_assoc, mul_assoc φ, hv.2 _ (B.mul_mem hc hb)]
    · rw [mul_assoc, h.corner_mul_e hμ]
    · rw [← mul_assoc, hv.2 c hc, zero_mul]

/-- **The stalk lemma**: under `StalkHyp`, `B` is all of `Q`. -/
theorem mem (r : Q) : r ∈ B := by
  classical
  have he := h.idem.eq
  -- Step 1: a nonzero rank-one element `u₀ ψ₀` of `B`.
  obtain ⟨u0, ψ0, hu0e, hψ0e, hu00, hψ00, hb0⟩ : ∃ u0 ψ0 : Q, u0 * e = u0 ∧ e * ψ0 = ψ0 ∧
      u0 ≠ 0 ∧ ψ0 ≠ 0 ∧ u0 * ψ0 ∈ B := by
    obtain ⟨N, σ, d, hd, h1⟩ := h.den K fun k => x k * e * y k
    obtain ⟨l, -, hl⟩ : ∃ l ∈ univ, σ l * d l ≠ 0 := by
      by_contra! hall
      apply h.ne_zero
      rw [← mul_one e, ← h1, sum_eq_zero fun l _ => hall l (mem_univ _), mul_zero]
    have hdl : d l ≠ 0 := fun h0 => hl (by rw [h0, mul_zero])
    obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, x k * e * (y k * d l) ≠ 0 := by
      by_contra! hall
      exact hdl (by rw [← h.expand_left (d l)]; exact sum_eq_zero fun k _ => hall k (mem_univ _))
    have hrw : x k * e * (y k * d l) = (x k * e) * (e * y k * d l) := by
      rw [show (x k * e) * (e * y k * d l) = x k * (e * e) * y k * d l by
        simp only [mul_assoc], he]; simp only [mul_assoc]
    refine ⟨x k * e, e * y k * d l, by rw [mul_assoc, he], by
      simp only [← mul_assoc, he], fun h0 => hk (by rw [hrw, h0, zero_mul]),
      fun h0 => hk (by rw [hrw, h0, mul_zero]), ?_⟩
    rw [← hrw, ← mul_assoc]
    exact (hd l).2 k
  -- Step 2: a non-nilpotent `b = u₀ ψ₁` with `ψ₁ u₀ = μ ≠ 0`.
  obtain ⟨c, hc, hμ0⟩ := h.exists_mul_ne_zero hu0e hu00 hψ00
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ1, ψ1 = ψ0 * c := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = ψ1 * u0 := ⟨_, rfl⟩
  rw [← hψ1, ← hμdef] at hμ0
  have hμ : e * μ * e = μ := by
    rw [hμdef, hψ1, ← mul_assoc e, ← mul_assoc e, hψ0e, mul_assoc _ u0, hu0e]
  have hψ1e : e * ψ1 = ψ1 := by rw [hψ1, ← mul_assoc, hψ0e]
  have hb : u0 * ψ1 ∈ B := by rw [hψ1, ← mul_assoc]; exact B.mul_mem hb0 hc
  have hbpow : ∀ i, (u0 * ψ1) ^ (i + 1) = u0 * μ ^ i * ψ1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, pow_succ, hμdef]
      simp only [mul_assoc]
  -- Step 3: a rank-one idempotent `ε = u ψ ∈ B` with `ψ u = e`.
  obtain ⟨c', hc', j, hj, hreg⟩ := h.reg _ hb
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = μ ^ i * ψ1 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = c' * u0 := ⟨_, rfl⟩
  have hψe : e * ψ = ψ := by
    rcases i with _ | i
    · simp [hψdef, hψ1e]
    · rw [hψdef, ← mul_assoc, h.e_mul_corner (h.corner_pow_succ hμ i)]
  have hue : u * e = u := by rw [hudef, mul_assoc, hu0e]
  have hψu0 : ψ * u0 = μ ^ (i + 1) := by
    rw [hψdef, pow_succ, hμdef]; simp only [mul_assoc]
  have hψ0' : ψ ≠ 0 := fun h0 => h.pow_succ_ne_zero hμ hμ0 i (by rw [← hψu0, h0, zero_mul])
  have hbj : (u0 * ψ1) ^ (i + 1) = u0 * ψ := by rw [hbpow, hψdef, mul_assoc]
  have hbj0 : (u0 * ψ1) ^ (i + 1) ≠ 0 := by
    rw [hbj]; exact h.mul_ne_zero_of hu0e hψe hu00 hψ0'
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = u * ψ := ⟨_, rfl⟩
  have hε : ε = c' * (u0 * ψ1) ^ (i + 1) := by rw [hbj, hεdef, hudef, mul_assoc]
  have hεB : ε ∈ B := by rw [hε]; exact B.mul_mem hc' (B.pow_mem hb _)
  have hεi : ε * ε = ε := by
    rw [hε]
    calc c' * (u0 * ψ1) ^ (i + 1) * (c' * (u0 * ψ1) ^ (i + 1))
        = c' * ((u0 * ψ1) ^ (i + 1) * c' * (u0 * ψ1) ^ (i + 1)) := by simp only [mul_assoc]
      _ = _ := by rw [hreg]
  have hu0' : u ≠ 0 := by
    intro h0
    apply hbj0
    rw [← hreg, mul_assoc, ← hε, hεdef, h0, zero_mul, mul_zero]
  have hψu : ψ * u = e := by
    by_contra hne
    have hκ : e * (ψ * u - e) * e = ψ * u - e := by
      rw [mul_sub, sub_mul, he, he, ← mul_assoc, hψe, mul_assoc, hue]
    obtain ⟨w, -, hκw, -⟩ := h.div _ hκ (sub_ne_zero.mpr hne)
    have huκ : u * (ψ * u - e) ≠ 0 := by
      intro h0
      apply hu0'
      rw [← hue, ← hκw, ← mul_assoc, h0, zero_mul]
    have huκe : u * (ψ * u - e) * e = u * (ψ * u - e) := by
      rw [mul_assoc, h.corner_mul_e hκ]
    apply h.mul_ne_zero_of huκe hψe huκ hψ0'
    rw [mul_sub, sub_mul, mul_assoc u e, hψe]
    rw [hεdef] at hεi
    rw [show u * (ψ * u) * ψ = u * ψ * (u * ψ) by simp only [mul_assoc], hεi, sub_self]
  -- Step 4: `Λ = {ψ c u}` is closed under right inverses.
  have hεc : ∀ c ∈ B, ε * c * ε ∈ B := fun c hc => B.mul_mem (B.mul_mem hεB hc) hεB
  have hinv : ∀ c ∈ B, ψ * c * u ≠ 0 → ∃ c'' ∈ B, (ψ * c * u) * (ψ * c'' * u) = e := by
    intro c hc hlam0
    obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = ψ * c * u := ⟨_, rfl⟩
    rw [← hlamdef] at hlam0 ⊢
    have hlam : e * lam * e = lam := by
      rw [hlamdef, ← mul_assoc e, ← mul_assoc e, hψe, mul_assoc _ u, hue]
    have hapow : ∀ k, (ε * c * ε) ^ (k + 1) = u * lam ^ (k + 1) * ψ := by
      intro k
      induction k with
      | zero => simp [hεdef, hlamdef, mul_assoc]
      | succ k ih =>
        rw [pow_succ, ih]
        calc u * lam ^ (k + 1) * ψ * (ε * c * ε)
            = u * lam ^ (k + 1) * (ψ * u) * (ψ * c * u) * ψ := by
              simp only [hεdef, mul_assoc]
          _ = _ := by
              rw [hψu, ← hlamdef, mul_assoc _ e, h.e_mul_corner hlam, pow_succ lam (k + 1),
                mul_assoc u]
    obtain ⟨z, hz, j', hj', hreg'⟩ := h.reg _ (hεc c hc)
    obtain ⟨i', rfl⟩ : ∃ i', j' = i' + 1 := ⟨j' - 1, by omega⟩
    rw [hapow] at hreg'
    have hp := h.corner_pow_succ hlam i'
    have hpl : e * lam ^ (i' + 1) = lam ^ (i' + 1) := h.e_mul_corner hp
    have hpr : lam ^ (i' + 1) * e = lam ^ (i' + 1) := h.corner_mul_e hp
    have key : lam ^ (i' + 1) * (ψ * z * u) * lam ^ (i' + 1) = lam ^ (i' + 1) := by
      have := congrArg (fun X => ψ * X * u) hreg'
      calc lam ^ (i' + 1) * (ψ * z * u) * lam ^ (i' + 1)
          = (ψ * u) * lam ^ (i' + 1) * (ψ * z * u) * lam ^ (i' + 1) * (ψ * u) := by
            rw [hψu, hpl, mul_assoc _ _ e, hpr]
        _ = ψ * (u * lam ^ (i' + 1) * ψ * z * (u * lam ^ (i' + 1) * ψ)) * u := by
            simp only [mul_assoc]
        _ = ψ * (u * lam ^ (i' + 1) * ψ) * u := this
        _ = lam ^ (i' + 1) := by
            rw [show ψ * (u * lam ^ (i' + 1) * ψ) * u = (ψ * u) * lam ^ (i' + 1) * (ψ * u) by
              simp only [mul_assoc], hψu, hpl, hpr]
    obtain ⟨w', -, -, hw'⟩ := h.div _ hp (h.pow_succ_ne_zero hlam hlam0 i')
    have hζ : (ψ * z * u) * lam ^ (i' + 1) = e := by
      have := congrArg (w' * ·) key
      have e1 : w' * (lam ^ (i' + 1) * (ψ * z * u) * lam ^ (i' + 1)) =
          e * (ψ * z * u) * lam ^ (i' + 1) := by
        rw [← hw']; simp only [mul_assoc]
      rw [e1, hw', h.e_mul_corner (show e * (ψ * z * u) * e = ψ * z * u by
        rw [← mul_assoc, ← mul_assoc, hψe, mul_assoc _ u, hue])] at this
      exact this
    -- `ι = ψ z u lam^{i'} = ψ (z (ε c)^{i'}) u`
    have hιform : ∀ k, (ψ * z * u) * lam ^ k = ψ * (z * (ε * c) ^ k) * u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, pow_succ, hlamdef, hεdef]
        simp only [mul_assoc]
    refine ⟨z * (ε * c) ^ i', B.mul_mem hz (B.pow_mem (B.mul_mem hεB hc) _), ?_⟩
    rw [← hιform]
    obtain ⟨w, hwc, hlamw, -⟩ := h.div _ hlam hlam0
    have hιlam : (ψ * z * u) * lam ^ i' * lam = e := by rw [mul_assoc, ← pow_succ, hζ]
    have hιe : (ψ * z * u) * lam ^ i' * e = (ψ * z * u) * lam ^ i' := by
      rcases i' with _ | i'
      · simp [mul_assoc, hue]
      · rw [mul_assoc, h.corner_mul_e (h.corner_pow_succ hlam i')]
    have : (ψ * z * u) * lam ^ i' = w := by
      rw [← hιe, ← hlamw, ← mul_assoc, hιlam, h.e_mul_corner hwc]
    rw [this, hlamw]
  -- Step 5: `Λ = eQe`.
  have hΛ : ∀ α, e * α * e = α → ∃ c ∈ B, α = ψ * c * u := by
    intro α hα
    by_contra hαΛ
    push Not at hαΛ
    obtain ⟨N, σ, d, hd, h1⟩ :=
      h.den (K + K) (Fin.append (fun k => u * α * y k) (fun k => u * y k))
    apply h.ne_zero
    suffices hd0 : ∀ l, d l = 0 by
      rw [← mul_one e, ← h1, sum_eq_zero fun l _ => by rw [hd0 l, mul_zero], mul_zero]
    intro l
    have hq1 : ∀ k, u * α * y k * d l ∈ B := fun k => by
      have := (hd l).2 (Fin.castAdd K k)
      rwa [Fin.append_left] at this
    have hq2 : ∀ k, u * y k * d l ∈ B := fun k => by
      have := (hd l).2 (Fin.natAdd K k)
      rwa [Fin.append_right] at this
    rw [← h.expand_left (d l)]
    refine sum_eq_zero fun k _ => ?_
    suffices hk : e * y k * d l = 0 by
      rw [show x k * e * (y k * d l) = x k * (e * y k * d l) by simp only [mul_assoc], hk,
        mul_zero]
    by_contra hk
    obtain ⟨c, hc, hlam0⟩ := h.exists_mul_ne_zero hue hu0' hk
    have hlam : e * y k * d l * c * u = ψ * (u * y k * d l * c) * u := by
      rw [show ψ * (u * y k * d l * c) * u = (ψ * u) * y k * d l * c * u by
        simp only [mul_assoc], hψu]
    rw [hlam] at hlam0
    obtain ⟨c'', hc'', hinv'⟩ := hinv _ (B.mul_mem (hq2 k) hc) hlam0
    have hαlam : α * (ψ * (u * y k * d l * c) * u) = ψ * (u * α * y k * d l * c) * u := by
      calc α * (ψ * (u * y k * d l * c) * u) = α * (e * y k * d l * c * u) := by rw [hlam]
        _ = α * y k * d l * c * u := by
          rw [show α * (e * y k * d l * c * u) = (α * e) * y k * d l * c * u by
            simp only [mul_assoc], h.corner_mul_e hα]
        _ = ψ * (u * α * y k * d l * c) * u := by
          rw [show ψ * (u * α * y k * d l * c) * u = (ψ * u) * α * y k * d l * c * u by
            simp only [mul_assoc], hψu, h.e_mul_corner hα]
    apply hαΛ (u * α * y k * d l * c * ε * c'')
      (B.mul_mem (B.mul_mem (B.mul_mem (hq1 k) hc) hεB) hc'')
    calc α = α * e := (h.corner_mul_e hα).symm
      _ = α * (ψ * (u * y k * d l * c) * u) * (ψ * c'' * u) := by
          rw [mul_assoc α, hinv']
      _ = _ := by rw [hαlam, hεdef]; simp only [mul_assoc]
  -- Step 6a: `g ψ ∈ B` for every column `g`.
  have h6a : ∀ g, g * e = g → g * ψ ∈ B := by
    set W : Set Q := {v | v * e = v ∧ ∀ γ, e * γ * e = γ → v * γ * ψ ∈ B} with hWdef
    have huW : u ∈ W := by
      refine ⟨hue, fun γ hγ => ?_⟩
      obtain ⟨c, hc, rfl⟩ := hΛ γ hγ
      have := hεc c hc
      rwa [hεdef, show u * ψ * c * (u * ψ) = u * (ψ * c * u) * ψ by
        simp only [mul_assoc]] at this
    have hall : ∀ g, g * e = g → g ∈ W := by
      by_contra! H
      obtain ⟨g, hg, hgW⟩ := H
      refine hu0' (h.dichotomy W (fun v hv => hv.1) (fun b hb v hv => ⟨?_, fun γ hγ => ?_⟩)
        (fun v hv μ hμ => ⟨?_, fun γ hγ => ?_⟩) hg hgW u huW)
      · rw [mul_assoc, hv.1]
      · simpa only [mul_assoc] using B.mul_mem hb (hv.2 γ hγ)
      · rw [mul_assoc, h.corner_mul_e hμ]
      · have hμγ : e * (μ * γ) * e = μ * γ := by
          rw [← mul_assoc, h.e_mul_corner hμ, mul_assoc, h.corner_mul_e hγ]
        simpa only [mul_assoc] using hv.2 _ hμγ
    intro g hg
    have := (hall g hg).2 e (by rw [he, he])
    rwa [mul_assoc, hψe] at this
  -- Step 6b: write `r` through the denominator identity.
  obtain ⟨N, σ, d, hd, h1⟩ := h.den K fun k => u * y k
  have hdl : ∀ l, d l = ∑ k, (x k * e * ψ) * (u * y k * d l) := by
    intro l
    conv_lhs => rw [← h.expand_left (d l)]
    refine sum_congr rfl fun k _ => ?_
    rw [show x k * e * ψ * (u * y k * d l) = x k * (e * (ψ * u)) * y k * d l by
      simp only [mul_assoc], hψu, he]
    simp only [mul_assoc]
  have : r = ∑ l, ∑ k, (r * σ l * x k * e * ψ) * (u * y k * d l) := by
    conv_lhs => rw [← mul_one r, ← h1]
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hdl l]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_assoc]
  rw [this]
  refine B.sum_mem fun l _ => B.sum_mem fun k _ => B.mul_mem ?_ ((hd l).2 k)
  have := h6a (r * σ l * x k * e) (by rw [mul_assoc _ e, he])
  exact this

end StalkHyp

end PIRegularStalk

end DartLean
