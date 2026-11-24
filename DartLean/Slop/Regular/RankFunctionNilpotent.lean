module

public import DartLean.Slop.Regular.RankFunction

@[expose] public section

/-!
# Nilpotents as rank-metric limits of nilpotents of fixed exponent

For a pseudo-rank function `N` on a ring `R` (`PseudoRankFunction`, Goodearl, *Von Neumann
Regular Rings*, ch. 16) and the metric `d(x, y) = N (x - y)`:

* `PseudoRankFunction.pow_sub_pow_le` — `N (x ^ m - y ^ m) ≤ m * N (x - y)` (telescoping
  `x^(m+1) - y^(m+1) = x^m (x - y) + (x^m - y^m) y`).
* `PseudoRankFunction.pow_eq_zero_of_forall_near` — if `x` has `N`-approximants `y` with
  `y ^ m = 0` (fixed `m`) arbitrarily close, then `N (x ^ m) = 0`, so `x ^ m = 0` when `N` is a
  rank function.
* `mul_one_sub_pow_eq_zero` — algebraic truncation: if `a ^ m * p = 0` and `p` fixes every right
  annihilator of `a ^ m`, then `(a * p) ^ m = 0` for `0 < m`.  For a regular source,
  `a ^ m * c * a ^ m = a ^ m` and `p = 1 - c * a ^ m` qualify, with `a - a * p = a * c * a ^ m`
  (`exists_pow_eq_zero_near_of_regular`): every `a` is within `N (f a ^ m)` of an element `b` with
  `b ^ m = 0`, after any ring hom `f` into `R`.
* `PseudoRankFunction.pow_eq_zero_iff_forall_near` / `isNilpotent_iff_forall_near_of_trunc` /
  `isNilpotent_iff_forall_near` (regular sources) — given a
  family of ring homs `f v : S v →+* R` with dense joint image and such truncations, `x ^ m = 0`
  iff `x` is an `N`-limit of images of elements `b` with `b ^ m = 0`; hence `x` is nilpotent iff
  it is such a limit for one fixed exponent `m > 0`.
-/

namespace DartLean

universe u v w

/-- Truncation: if `a ^ m * p = 0` and `p` fixes every element killed by `a ^ m` on the left,
then `p * a * p = a * p`. -/
theorem mul_mul_eq_of_support {S : Type v} [Ring S] {a p : S} {m : ℕ} (h0 : a ^ m * p = 0)
    (hsupp : ∀ t, a ^ m * t = 0 → p * t = t) : p * (a * p) = a * p :=
  hsupp _ (by rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc, h0, mul_zero])

/-- Truncation: under the hypotheses of `mul_mul_eq_of_support`, `(a * p) ^ m = 0` for `0 < m`. -/
theorem mul_pow_eq_zero_of_support {S : Type v} [Ring S] {a p : S} {m : ℕ} (hm : 0 < m)
    (h0 : a ^ m * p = 0) (hsupp : ∀ t, a ^ m * t = 0 → p * t = t) : (a * p) ^ m = 0 := by
  have hpap := mul_mul_eq_of_support h0 hsupp
  have key : ∀ k : ℕ, (a * p) ^ (k + 1) = a ^ (k + 1) * p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, mul_assoc, hpap, ← mul_assoc, ← pow_succ]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [key, h0]

/-- Truncation for a regular element `a ^ m`: if `a ^ m * c * a ^ m = a ^ m` then
`b = a * (1 - c * a ^ m)` has `b ^ m = 0` (`0 < m`) and `a - b = a * c * a ^ m`. -/
theorem pow_eq_zero_of_inner_inverse {S : Type v} [Ring S] {a c : S} {m : ℕ} (hm : 0 < m)
    (hc : a ^ m * c * a ^ m = a ^ m) :
    (a * (1 - c * a ^ m)) ^ m = 0 ∧ a - a * (1 - c * a ^ m) = a * c * a ^ m := by
  refine ⟨mul_pow_eq_zero_of_support hm ?_ ?_, by noncomm_ring⟩
  · rw [mul_sub, mul_one, ← mul_assoc, hc, sub_self]
  · intro t ht
    rw [sub_mul, one_mul, mul_assoc, ht, mul_zero, sub_zero]

namespace PseudoRankFunction

variable {R : Type u} [Ring R] (N : PseudoRankFunction R)

/-- `N (x ^ m - y ^ m) ≤ m * N (x - y)`. -/
theorem pow_sub_pow_le (x y : R) (m : ℕ) : N (x ^ m - y ^ m) ≤ m * N (x - y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : x ^ (m + 1) - y ^ (m + 1) = x ^ m * (x - y) + (x ^ m - y ^ m) * y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hsplit]
    calc N (x ^ m * (x - y) + (x ^ m - y ^ m) * y)
        ≤ N (x ^ m * (x - y)) + N ((x ^ m - y ^ m) * y) := N.add_le _ _
      _ ≤ N (x - y) + m * N (x - y) :=
          add_le_add (N.mul_le_right _ _) ((N.mul_le_left _ _).trans ih)
      _ = ((m + 1 : ℕ) : ℝ) * N (x - y) := by push_cast; ring

/-- If `x` has approximants `y` with `y ^ m = 0` arbitrarily close in `N`, then `N (x ^ m) = 0`. -/
theorem pow_eq_zero_of_forall_near {x : R} {m : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : R, y ^ m = 0 ∧ N (x - y) < ε) : N (x ^ m) = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (N.nonneg _)
  obtain ⟨y, hy, hxy⟩ := h (ε / (m + 1)) (by positivity)
  have h1 := N.pow_sub_pow_le x y m
  rw [hy, sub_zero] at h1
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h2 : (m : ℝ) * N (x - y) ≤ (m + 1) * N (x - y) := by
    nlinarith [N.nonneg (x - y)]
  have h3 : (m + 1 : ℝ) * N (x - y) < ε := by
    rwa [lt_div_iff₀ hm, mul_comm] at hxy
  linarith

variable {V : Type w} {S : V → Type v} [∀ i, Ring (S i)]

/-- Regular source: every `a` is within `N (f a ^ m)` of the image of some `b` with `b ^ m = 0`. -/
theorem exists_pow_eq_zero_near_of_regular {T : Type v} [Ring T] (hT : IsVonNeumannRegular T)
    (f : T →+* R) {m : ℕ} (hm : 0 < m) (a : T) :
    ∃ b : T, b ^ m = 0 ∧ N (f a - f b) ≤ N (f a ^ m) := by
  obtain ⟨c, hc⟩ := hT (a ^ m)
  obtain ⟨hb, hab⟩ := pow_eq_zero_of_inner_inverse hm hc.symm
  refine ⟨_, hb, ?_⟩
  rw [← map_sub, hab, map_mul, ← map_pow]
  exact N.mul_le_right _ _

/-- Density plus truncation: if `x ^ m = 0`, then `x` has `N`-approximants `f i b` with
`b ^ m = 0`, provided the joint image of the `f i` is dense and every `a : S i` is within
`N (f i a ^ m)` of some `f i b` with `b ^ m = 0`. -/
theorem forall_near_of_pow_eq_zero (f : ∀ i, S i →+* R) {m : ℕ}
    (trunc : ∀ i (a : S i), ∃ b : S i, b ^ m = 0 ∧ N (f i a - f i b) ≤ N (f i a ^ m))
    (dense : ∀ (x : R) (ε : ℝ), 0 < ε → ∃ i a, N (x - f i a) < ε) {x : R} (hx : x ^ m = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ i, ∃ b : S i, b ^ m = 0 ∧ N (x - f i b) < ε := by
  obtain ⟨i, a, ha⟩ := dense x (ε / (m + 1)) (by positivity)
  obtain ⟨b, hb, hab⟩ := trunc i a
  refine ⟨i, b, hb, ?_⟩
  have h1 := N.pow_sub_pow_le (f i a) x m
  rw [hx, sub_zero, N.sub_comm] at h1
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h3 : (m + 1 : ℝ) * N (x - f i a) < ε := by
    rwa [lt_div_iff₀ hm, mul_comm] at ha
  calc N (x - f i b) ≤ N (x - f i a) + N (f i a - f i b) := N.sub_le_sub _ _ _
    _ ≤ N (x - f i a) + m * N (x - f i a) := by linarith
    _ = (m + 1) * N (x - f i a) := by ring
    _ < ε := h3

/-- **Fixed-exponent criterion.** For a rank function `N`, `x ^ m = 0` iff `x` is an `N`-limit of
images `f i b` with `b ^ m = 0` (dense joint image, truncation as in
`forall_near_of_pow_eq_zero`). -/
theorem pow_eq_zero_iff_forall_near (hN : N.IsRankFunction) (f : ∀ i, S i →+* R) {m : ℕ}
    (trunc : ∀ i (a : S i), ∃ b : S i, b ^ m = 0 ∧ N (f i a - f i b) ≤ N (f i a ^ m))
    (dense : ∀ (x : R) (ε : ℝ), 0 < ε → ∃ i a, N (x - f i a) < ε) (x : R) :
    x ^ m = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ i, ∃ b : S i, b ^ m = 0 ∧ N (x - f i b) < ε := by
  refine ⟨fun hx ↦ N.forall_near_of_pow_eq_zero f trunc dense hx, fun h ↦ hN _ ?_⟩
  refine N.pow_eq_zero_of_forall_near fun ε hε ↦ ?_
  obtain ⟨i, b, hb, hxb⟩ := h ε hε
  exact ⟨f i b, by rw [← map_pow, hb, _root_.map_zero], hxb⟩

/-- **Nilpotents as limits**: `x` is nilpotent iff for one exponent `m > 0` it is an `N`-limit of
images `f i b` with `b ^ m = 0`, when the joint image of the `f i` is dense and every exponent
`m > 0` admits truncations as in `forall_near_of_pow_eq_zero`. -/
theorem isNilpotent_iff_forall_near_of_trunc (hN : N.IsRankFunction) (f : ∀ i, S i →+* R)
    (trunc : ∀ m : ℕ, 0 < m → ∀ i (a : S i),
      ∃ b : S i, b ^ m = 0 ∧ N (f i a - f i b) ≤ N (f i a ^ m))
    (dense : ∀ (x : R) (ε : ℝ), 0 < ε → ∃ i a, N (x - f i a) < ε) (x : R) :
    IsNilpotent x ↔ ∃ m : ℕ, 0 < m ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, ∃ b : S i, b ^ m = 0 ∧ N (x - f i b) < ε := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, m.succ_pos, ?_⟩
    rw [← N.pow_eq_zero_iff_forall_near hN f (trunc _ m.succ_pos) dense]
    rw [pow_succ, hm, zero_mul]
  · rintro ⟨m, hm, h⟩
    exact ⟨m, (N.pow_eq_zero_iff_forall_near hN f (trunc m hm) dense x).2 h⟩

/-- `isNilpotent_iff_forall_near_of_trunc` for regular sources `S i`
(truncation by `exists_pow_eq_zero_near_of_regular`). -/
theorem isNilpotent_iff_forall_near (hN : N.IsRankFunction) (f : ∀ i, S i →+* R)
    (hS : ∀ i, IsVonNeumannRegular (S i))
    (dense : ∀ (x : R) (ε : ℝ), 0 < ε → ∃ i a, N (x - f i a) < ε) (x : R) :
    IsNilpotent x ↔ ∃ m : ℕ, 0 < m ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, ∃ b : S i, b ^ m = 0 ∧ N (x - f i b) < ε :=
  N.isNilpotent_iff_forall_near_of_trunc hN f
    (fun _ hm i a ↦ N.exists_pow_eq_zero_near_of_regular (hS i) (f i) hm a) dense x

end PseudoRankFunction

end DartLean
