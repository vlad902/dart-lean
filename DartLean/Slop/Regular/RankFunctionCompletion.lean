module

public import DartLean.Slop.Regular.RankFunction
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Sequences
public import Batteries.Tactic.Lint.Basic
public import Batteries.Tactic.Lint.Misc
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The `N`-completion of a regular ring (Goodearl, *Von Neumann Regular Rings*, ch. 19)

K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, ch. 19 (pp. 282–292), in the abstract.

**Setting.**  `R` is a ring with a pseudo-rank function `N` (`DartLean/Slop/Regular/RankFunction.lean`),
carrying a (pseudo)metric uniform structure with `dist x y = N (x - y)` (Goodearl's `N`-metric,
p. 282) for which `R` is a uniform additive group and a topological ring.  (A bare ring with a
pseudo-rank function is put in this setting by the type synonym `PseudoRankFunction.WithRank`
below; the concrete tower `lim→ M_{n_v}(E)` of `DartLean/Slop/Regular/RankCompletion.lean` is in it
already.)  The `N`-completion is Mathlib's `UniformSpace.Completion R`, a ring.

* `extend N` — the continuous extension of `N` to the completion; `dist_eq_extend`
  (Goodearl 19.6(c)).
* `exists_quasiInv_near` — replacement for Goodearl's Lemma 19.2 (p. 283): if `a₁ g₁ a₁ = a₁`,
  every `a₂` has a quasi-inverse `g₂` with `N(g₁ - g₂) ≤ 3 N(a₁ - a₂)`; the proof is purely
  ring-theoretic (with `u = a₂ - a₂ g₁ a₂`, `z` a quasi-inverse of `u` and `w = z u z`,
  `g₂ = g₁ + (1 - g₁ a₂) w (1 - a₂ g₁)`).
* `isVonNeumannRegular_completion` — **Goodearl 19.6(a)** (p. 284).
* `exists_idempotent_near`, `exists_orthogonal_near`, `exists_idempotent_seq`,
  `exists_orthogonal_seq` — **Goodearl 19.3, 19.4, 19.5** (pp. 283–284).
* `completionRank`, `isRankFunction_completionRank` — **Goodearl 19.6(b)**: the extension is a
  rank function on the completion.
* `injective_completion`, `injective_completion_op` — **Goodearl 19.7** (p. 285): the completion
  is left and right self-injective (via `PseudoRankFunction.injective`).
* `NCompletion N` (via the type synonym `WithRank N`) — the `N`-completion of a bare ring with a
  pseudo-rank function; `ncompletion_regular_rank`, `ncompletion_injective`.

Simplicity (Goodearl 19.14/19.16) is in `DartLean/Slop/Regular/RankFunctionSimple.lean`.
-/

namespace DartLean

universe u

namespace PseudoRankFunction

open UniformSpace

/-- Every point of the completion of a pseudometric space is a limit of a sequence. -/
theorem _root_.DartLean.exists_seq_tendsto_completion_coe {α : Type u} [PseudoMetricSpace α]
    (x : Completion α) :
    ∃ a : ℕ → α, Filter.Tendsto (fun n ↦ (a n : Completion α)) Filter.atTop (nhds x) := by
  have hx : x ∈ closure (Set.range ((↑) : α → Completion α)) := by
    rw [Completion.denseRange_coe.closure_range]; trivial
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hu
  exact ⟨a, by simpa [ha] using hlim⟩

section RingLemmas

variable {R : Type u} [Ring R] (N : PseudoRankFunction R)

/-- Replacement for **Goodearl, Lemma 19.2** (p. 283): if `a₁ g₁ a₁ = a₁`, then `a₂` has a
quasi-inverse `g₂` with `N(g₁ - g₂) ≤ 3 N(a₁ - a₂)`. -/
theorem exists_quasiInv_near (hreg : IsVonNeumannRegular R) (a₁ g₁ a₂ : R)
    (h : a₁ * g₁ * a₁ = a₁) :
    ∃ g₂, a₂ * g₂ * a₂ = a₂ ∧ N (g₁ - g₂) ≤ 3 * N (a₁ - a₂) := by
  set u := a₂ - a₂ * g₁ * a₂ with hu
  obtain ⟨z, hz⟩ := hreg u
  set w := z * u * z with hw
  have huwu : u * w * u = u := by
    rw [hw]
    calc u * (z * u * z) * u = (u * z * u) * z * u := by noncomm_ring
      _ = u := by rw [← hz, ← hz]
  refine ⟨g₁ + (1 - g₁ * a₂) * w * (1 - a₂ * g₁), ?_, ?_⟩
  · calc a₂ * (g₁ + (1 - g₁ * a₂) * w * (1 - a₂ * g₁)) * a₂
          = a₂ * g₁ * a₂ + (a₂ - a₂ * g₁ * a₂) * w * (a₂ - a₂ * g₁ * a₂) := by noncomm_ring
        _ = a₂ := by rw [← hu, huwu, hu]; abel
  · have hN3 : N u ≤ 3 * N (a₁ - a₂) := by
      have hsplit : u = -(a₁ - a₂) + (a₁ - a₂) * g₁ * a₁ + a₂ * g₁ * (a₁ - a₂) := by
        rw [hu, show a₂ - a₂ * g₁ * a₂ = a₂ - a₂ * g₁ * a₂ + (a₁ * g₁ * a₁ - a₁) by
          rw [h, sub_self, add_zero]]
        noncomm_ring
      have h1 := N.add_le (-(a₁ - a₂) + (a₁ - a₂) * g₁ * a₁) (a₂ * g₁ * (a₁ - a₂))
      have h2 := N.add_le (-(a₁ - a₂)) ((a₁ - a₂) * g₁ * a₁)
      have h3 : N ((a₁ - a₂) * g₁ * a₁) ≤ N (a₁ - a₂) :=
        (N.mul_le_left _ _).trans (N.mul_le_left _ _)
      have h4 : N (a₂ * g₁ * (a₁ - a₂)) ≤ N (a₁ - a₂) := N.mul_le_right _ _
      rw [hsplit]
      rw [N.map_neg] at h2
      linarith
    have hw' : N w ≤ N u := by
      rw [hw]
      exact (N.mul_le_left _ _).trans (N.mul_le_right _ _)
    have hdiff : g₁ - (g₁ + (1 - g₁ * a₂) * w * (1 - a₂ * g₁)) =
        -((1 - g₁ * a₂) * w * (1 - a₂ * g₁)) := by abel
    rw [hdiff, N.map_neg]
    calc N ((1 - g₁ * a₂) * w * (1 - a₂ * g₁)) ≤ N w :=
          (N.mul_le_left _ _).trans (N.mul_le_right _ _)
      _ ≤ N u := hw'
      _ ≤ 3 * N (a₁ - a₂) := hN3

/-- **Goodearl, Lemma 19.3** (p. 283), with its rank consequence: every `x` is within
`N(x² - x)` of an idempotent. -/
theorem exists_idempotent_near (hreg : IsVonNeumannRegular R) (x : R) :
    ∃ g : R, IsIdempotentElem g ∧ N (x - g) ≤ N (x * x - x) := by
  set u := x * x - x with hu
  obtain ⟨z, hz⟩ := hreg u
  set f := z * u with hfdef
  have huf : u * f = u := by rw [hfdef, ← mul_assoc, ← hz]
  have hxg : x * (x - x * f) = x - x * f := by
    have h0 : x * x * f - x * f = x * x - x := by rw [← sub_mul]; exact huf
    rw [mul_sub, ← mul_assoc]
    calc x * x - x * x * f = x * x - (x * x * f - x * f) - x * f := by abel
      _ = x - x * f := by rw [h0]; abel
  have hfg : f * (x - x * f) = 0 := by
    have hx2 : x * x * (x - x * f) = x - x * f := by rw [mul_assoc, hxg, hxg]
    rw [hfdef, mul_assoc, hu, sub_mul, hx2, hxg, sub_self, mul_zero]
  refine ⟨x - x * f, ?_, ?_⟩
  · change (x - x * f) * (x - x * f) = x - x * f
    rw [sub_mul, hxg, mul_assoc, hfg, mul_zero, sub_zero]
  · rw [sub_sub_cancel]
    exact (N.mul_le_right _ _).trans (N.mul_le_right _ _)

/-- Inside `g`: an idempotent `e' ≤ g` (`g e' = e' g = e'`) with `e' R = g h R` and
`N e' ≤ N (g h)`. -/
theorem exists_sub_idempotent (hreg : IsVonNeumannRegular R) (g h : R) (hg : IsIdempotentElem g) :
    ∃ e' : R, IsIdempotentElem e' ∧ g * e' = e' ∧ e' * g = e' ∧ e' * (g * h) = g * h ∧
      N e' ≤ N (g * h) := by
  obtain ⟨z, hz⟩ := hreg (g * h)
  set p := g * h * z with hp
  have hgp : g * p = p := by rw [hp, ← mul_assoc, ← mul_assoc, hg.eq]
  have hpgh : p * (g * h) = g * h := by rw [hp, ← hz]
  have hpp : p * p = p := by
    change p * (g * h * z) = p
    rw [← mul_assoc, hpgh, hp]
  refine ⟨p * g, ?_, ?_, ?_, ?_, ?_⟩
  · change p * g * (p * g) = p * g
    rw [mul_assoc, ← mul_assoc g, hgp, ← mul_assoc, hpp]
  · rw [← mul_assoc, hgp]
  · rw [mul_assoc, hg.eq]
  · rw [mul_assoc, ← mul_assoc g, hg.eq, hpgh]
  · exact (N.mul_le_left _ _).trans (N.mul_le_left _ _)

/-- **Goodearl, Lemma 19.4** (p. 284), with its rank consequence: idempotents `g, h` can be
replaced by orthogonal idempotents `e, f` with `N(g - e) ≤ N(g h)` and `N(h - f) ≤ N(h g)`. -/
theorem exists_orthogonal_near (hreg : IsVonNeumannRegular R) (g h : R) (hg : IsIdempotentElem g)
    (hh : IsIdempotentElem h) :
    ∃ e f : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f = 0 ∧ f * e = 0 ∧
      N (g - e) ≤ N (g * h) ∧ N (h - f) ≤ N (h * g) := by
  obtain ⟨p, hp, hgp, hpg, hpgh, hNp⟩ := N.exists_sub_idempotent hreg g h hg
  obtain ⟨q, hq, hhq, hqh, hqhg, hNq⟩ := N.exists_sub_idempotent hreg h g hh
  have hidem : ∀ {a b : R}, IsIdempotentElem a → IsIdempotentElem b → a * b = b →
      b * a = b → IsIdempotentElem (a - b) := by
    intro a b ha hb hab hba
    change (a - b) * (a - b) = a - b
    rw [sub_mul, mul_sub, mul_sub, ha.eq, hb.eq, hab, hba]; abel
  have h1 : (g - p) * (g * h) = 0 := by rw [sub_mul, ← mul_assoc, hg.eq, hpgh, sub_self]
  have h2 : (h - q) * (h * g) = 0 := by rw [sub_mul, ← mul_assoc, hh.eq, hqhg, sub_self]
  have hEg : (g - p) * g = g - p := by rw [sub_mul, hg.eq, hpg]
  have hFh : (h - q) * h = h - q := by rw [sub_mul, hh.eq, hqh]
  have hhF : h * (h - q) = h - q := by rw [mul_sub, hh.eq, hhq]
  have hgE : g * (g - p) = g - p := by rw [mul_sub, hg.eq, hgp]
  refine ⟨g - p, h - q, hidem hg hp hgp hpg, hidem hh hq hhq hqh, ?_, ?_, ?_, ?_⟩
  · rw [← hEg, ← hhF, mul_assoc, ← mul_assoc g, ← mul_assoc, h1, zero_mul]
  · rw [← hFh, ← hgE, mul_assoc, ← mul_assoc h, ← mul_assoc, h2, zero_mul]
  · rwa [sub_sub_cancel]
  · rwa [sub_sub_cancel]



end RingLemmas

section Metric

variable {R : Type u} [Ring R] [PseudoMetricSpace R]
variable (N : PseudoRankFunction R) (hd : ∀ x y : R, dist x y = N (x - y))

include hd in
theorem lipschitz : LipschitzWith 1 N := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, hd]
  exact N.abs_sub_le a b

/-- The continuous extension of `N` to the `N`-completion (Goodearl 19.6(b)). -/
noncomputable def extend : Completion R → ℝ := Completion.extension N

theorem continuous_extend : Continuous (N.extend) := Completion.continuous_extension

include hd in
@[simp] theorem extend_coe (a : R) : N.extend a = N a :=
  Completion.extension_coe (N.lipschitz hd).uniformContinuous a

end Metric

section Completion

variable {R : Type u} [Ring R] [PseudoMetricSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
variable (N : PseudoRankFunction R) (hd : ∀ x y : R, dist x y = N (x - y))

include hd in
/-- **Goodearl 19.6(c)**: the completed metric is the `N̄`-metric. -/
theorem dist_eq_extend (x y : Completion R) : dist x y = N.extend (x - y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      exact isClosed_eq continuous_dist
        ((N.continuous_extend).comp (continuous_fst.sub continuous_snd))
  | ih a b =>
      rw [Completion.dist_eq, ← Completion.coe_sub, N.extend_coe hd, hd]

/-! ### The cheap axioms for the extension -/

include hd

omit [IsUniformAddGroup R] [IsTopologicalRing R] in
theorem extend_nonneg (x : Completion R) : 0 ≤ N.extend x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le continuous_const N.continuous_extend
  | ih a => rw [N.extend_coe hd]; exact N.nonneg a

theorem extend_add_le (x y : Completion R) : N.extend (x + y) ≤ N.extend x + N.extend y := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      exact isClosed_le (N.continuous_extend.comp (continuous_fst.add continuous_snd))
        ((N.continuous_extend.comp continuous_fst).add (N.continuous_extend.comp continuous_snd))
  | ih a b =>
      rw [← Completion.coe_add, N.extend_coe hd, N.extend_coe hd, N.extend_coe hd]
      exact N.add_le a b

theorem extend_mul_le_left (x y : Completion R) : N.extend (x * y) ≤ N.extend x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      exact isClosed_le (N.continuous_extend.comp (continuous_fst.mul continuous_snd))
        (N.continuous_extend.comp continuous_fst)
  | ih a b =>
      rw [← Completion.coe_mul, N.extend_coe hd, N.extend_coe hd]
      exact N.mul_le_left a b

theorem extend_mul_le_right (x y : Completion R) : N.extend (x * y) ≤ N.extend y := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      exact isClosed_le (N.continuous_extend.comp (continuous_fst.mul continuous_snd))
        (N.continuous_extend.comp continuous_snd)
  | ih a b =>
      rw [← Completion.coe_mul, N.extend_coe hd, N.extend_coe hd]
      exact N.mul_le_right a b

theorem extend_neg (x : Completion R) : N.extend (-x) = N.extend x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (N.continuous_extend.comp continuous_neg) N.continuous_extend
  | ih a => rw [← Completion.coe_neg, N.extend_coe hd, N.extend_coe hd, N.map_neg]

theorem extend_eq_dist (x : Completion R) : N.extend x = dist x 0 := by
  rw [N.dist_eq_extend hd, sub_zero]

@[simp] theorem extend_zero : N.extend 0 = 0 := by rw [N.extend_eq_dist hd, dist_self]

theorem extend_eq_zero_iff (x : Completion R) : N.extend x = 0 ↔ x = 0 := by
  rw [N.extend_eq_dist hd, dist_eq_zero]

omit [IsUniformAddGroup R] [IsTopologicalRing R] in
@[simp] theorem extend_one : N.extend 1 = 1 := by
  rw [← Completion.coe_one, N.extend_coe hd, N.map_one]

/-! ### Goodearl 19.2 and 19.6(a): the completion is regular -/

/-- **Goodearl, Theorem 19.6(a)** (p. 284): the `N`-completion of a regular ring is regular. -/
theorem isVonNeumannRegular_completion (hreg : IsVonNeumannRegular R) :
    IsVonNeumannRegular (Completion R) := by
  intro x
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / 4 / 2 ^ n := fun n ↦ by positivity
  choose a ha using fun n : ℕ ↦
    (Completion.denseRange_coe (α := R)).exists_dist_lt x (hε n)
  have hstep : ∀ n, dist (a n) (a (n + 1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    rw [← Completion.dist_eq]
    have h1 := ha n
    have h2 := ha (n + 1)
    have h3 := dist_triangle_left ((a n : Completion R)) (a (n + 1) : Completion R) x
    rw [pow_succ] at h2
    have : (1 : ℝ) / 4 / (2 ^ n * 2) = 1 / 8 / 2 ^ n := by field_simp; norm_num
    have h4 : (1 : ℝ) / 4 / 2 ^ n + 1 / 8 / 2 ^ n ≤ 1 / 2 / 2 ^ n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  choose F hF1 hF2 using fun n (g : R) (hg : a n * g * a n = a n) ↦
    N.exists_quasiInv_near hreg (a n) g (a (n + 1)) hg
  obtain ⟨g0, hg0⟩ := hreg (a 0)
  let s : (n : ℕ) → {g : R // a n * g * a n = a n} := fun n ↦
    Nat.rec ⟨g0, hg0.symm⟩ (fun n p ↦ ⟨F n p.val p.property, hF1 n p.val p.property⟩) n
  have hs : ∀ n, (s (n + 1)).val = F n (s n).val (s n).property := fun n ↦ rfl
  have hcauchy : CauchySeq (fun n ↦ (s n).val) := by
    refine cauchySeq_of_le_geometric_two (C := 3) fun n ↦ ?_
    rw [hd, hs]
    refine (hF2 n _ _).trans ?_
    rw [← hd]
    have := hstep n
    have : (3 : ℝ) / 2 / 2 ^ n = 3 * (1 / 2 / 2 ^ n) := by ring
    nlinarith
  have hcauchy' : CauchySeq (fun n ↦ ((s n).val : Completion R)) :=
    hcauchy.map (Completion.uniformContinuous_coe _)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy'
  have hx : Filter.Tendsto (fun n ↦ ((a n : R) : Completion R)) Filter.atTop (nhds x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (ha n).le) ?_
    have : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / 4 * (1 / 2) ^ n) Filter.atTop
        (nhds (1 / 4 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    field_simp
    rw [← mul_pow]; norm_num
  refine ⟨y, tendsto_nhds_unique hx ?_⟩
  have hlim := (hx.mul hy).mul hx
  refine hlim.congr fun n ↦ ?_
  rw [← Completion.coe_mul, ← Completion.coe_mul, (s n).property]

/-! ### Goodearl 19.3–19.5: approximating (orthogonal) idempotents -/

omit [IsUniformAddGroup R] [IsTopologicalRing R] in
/-- If `aₙ → x` and `N(aₙ - bₙ) ≤ cₙ → 0`, then `bₙ → x`. -/
theorem tendsto_of_sub_le {a b : ℕ → R} {c : ℕ → ℝ} {x : Completion R}
    (ha : Filter.Tendsto (fun n ↦ (a n : Completion R)) Filter.atTop (nhds x))
    (hc : Filter.Tendsto c Filter.atTop (nhds 0)) (hab : ∀ n, N (a n - b n) ≤ c n) :
    Filter.Tendsto (fun n ↦ (b n : Completion R)) Filter.atTop (nhds x) := by
  have hdist : Filter.Tendsto (fun n ↦ dist (b n : Completion R) (a n : Completion R))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hc
    rw [Completion.dist_eq, dist_comm, hd]
    exact hab n
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_triangle (b n : Completion R) (a n : Completion R) x) (by
      have := hdist.add (tendsto_iff_dist_tendsto_zero.mp ha)
      rwa [zero_add] at this))

omit [IsUniformAddGroup R] [IsTopologicalRing R] in
/-- `N̄` along a convergent sequence from `R`. -/
theorem tendsto_extend {a : ℕ → R} {x : Completion R}
    (ha : Filter.Tendsto (fun n ↦ (a n : Completion R)) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n ↦ N (a n)) Filter.atTop (nhds (N.extend x)) := by
  have := ((N.continuous_extend).tendsto x).comp ha
  refine this.congr fun n ↦ ?_
  simp [Function.comp, N.extend_coe hd]

/-- **Goodearl, Lemma 19.3 in the completion**: an idempotent of the completion is a limit of
idempotents of `R`. -/
theorem exists_idempotent_seq (hreg : IsVonNeumannRegular R) {e : Completion R}
    (he : IsIdempotentElem e) :
    ∃ g : ℕ → R, (∀ n, IsIdempotentElem (g n)) ∧
      Filter.Tendsto (fun n ↦ (g n : Completion R)) Filter.atTop (nhds e) := by
  obtain ⟨x, hx⟩ := exists_seq_tendsto_completion_coe e
  choose g hg hNg using fun n ↦ N.exists_idempotent_near hreg (x n)
  refine ⟨g, hg, N.tendsto_of_sub_le hd hx ?_ hNg⟩
  have h2 : Filter.Tendsto (fun n ↦ ((x n * x n - x n : R) : Completion R)) Filter.atTop
      (nhds (e * e - e)) := by
    refine ((hx.mul hx).sub hx).congr fun n ↦ ?_
    rw [Completion.coe_sub, Completion.coe_mul]
  have := N.tendsto_extend hd h2
  rwa [he.eq, sub_self, N.extend_zero hd] at this

/-- **Goodearl, Lemma 19.5** (p. 284): orthogonal idempotents of the completion are limits of
orthogonal idempotents of `R`. -/
theorem exists_orthogonal_seq (hreg : IsVonNeumannRegular R) {e f : Completion R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) :
    ∃ a b : ℕ → R, (∀ n, IsIdempotentElem (a n) ∧ IsIdempotentElem (b n) ∧
        a n * b n = 0 ∧ b n * a n = 0) ∧
      Filter.Tendsto (fun n ↦ (a n : Completion R)) Filter.atTop (nhds e) ∧
      Filter.Tendsto (fun n ↦ (b n : Completion R)) Filter.atTop (nhds f) := by
  obtain ⟨g, hg, hgl⟩ := N.exists_idempotent_seq hd hreg he
  obtain ⟨h, hh, hhl⟩ := N.exists_idempotent_seq hd hreg hf
  choose a b ha hb hab hba hNa hNb using fun n ↦
    N.exists_orthogonal_near hreg (g n) (h n) (hg n) (hh n)
  refine ⟨a, b, fun n ↦ ⟨ha n, hb n, hab n, hba n⟩, ?_, ?_⟩
  · refine N.tendsto_of_sub_le hd hgl ?_ hNa
    have := N.tendsto_extend hd ((hgl.mul hhl).congr fun n ↦ (Completion.coe_mul _ _).symm)
    rwa [hef, N.extend_zero hd] at this
  · refine N.tendsto_of_sub_le hd hhl ?_ hNb
    have := N.tendsto_extend hd ((hhl.mul hgl).congr fun n ↦ (Completion.coe_mul _ _).symm)
    rwa [hfe, N.extend_zero hd] at this

/-- **Goodearl, Theorem 19.6(b)** (p. 284), the additivity axiom for the extension. -/
theorem extend_add_of_orthogonal (hreg : IsVonNeumannRegular R) {e f : Completion R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) :
    N.extend (e + f) = N.extend e + N.extend f := by
  obtain ⟨a, b, hab, hal, hbl⟩ := N.exists_orthogonal_seq hd hreg he hf hef hfe
  have h1 := N.tendsto_extend hd ((hal.add hbl).congr fun n ↦
    (Completion.coe_add (a n) (b n)).symm)
  have h2 := (N.tendsto_extend hd hal).add (N.tendsto_extend hd hbl)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  obtain ⟨ha, hb, hab, hba⟩ := hab n
  exact (N.add_of_orthogonal ha hb hab hba).symm

/-- **Goodearl, Theorem 19.6(b)** (p. 284): the extension `N̄` as a pseudo-rank function on the
`N`-completion. -/
noncomputable def completionRank (hreg : IsVonNeumannRegular R) :
    PseudoRankFunction (Completion R) where
  toFun := N.extend
  nonneg' := N.extend_nonneg hd
  map_one' := N.extend_one hd
  mul_le_left' := N.extend_mul_le_left hd
  mul_le_right' := N.extend_mul_le_right hd
  add_of_orthogonal' := N.extend_add_of_orthogonal hd hreg
  add_le' := N.extend_add_le hd

@[simp] theorem completionRank_apply (hreg : IsVonNeumannRegular R) (x : Completion R) :
    N.completionRank hd hreg x = N.extend x := rfl

/-- **Goodearl 19.6(b)**: `N̄` is a rank function. -/
theorem isRankFunction_completionRank (hreg : IsVonNeumannRegular R) :
    (N.completionRank hd hreg).IsRankFunction := fun x hx ↦ (N.extend_eq_zero_iff hd x).mp hx

/-- **Goodearl 19.6(d)**: the completion is complete in the `N̄`-metric. -/
theorem isNComplete_completionRank (hreg : IsVonNeumannRegular R) :
    (N.completionRank hd hreg).IsNComplete :=
  (N.completionRank hd hreg).isNComplete_of_completeSpace (N.dist_eq_extend hd)

/-- **Goodearl, Theorem 19.7** (p. 285): the `N`-completion of a regular ring is left
self-injective. -/
theorem injective_completion (hreg : IsVonNeumannRegular R) :
    Module.Injective (Completion R) (Completion R) :=
  (N.completionRank hd hreg).injective (N.isRankFunction_completionRank hd hreg)
    (N.isVonNeumannRegular_completion hd hreg) (N.isNComplete_completionRank hd hreg)

/-- **Goodearl, Theorem 19.7** (p. 285): the `N`-completion of a regular ring is right
self-injective. -/
theorem injective_completion_op (hreg : IsVonNeumannRegular R) :
    Module.Injective (Completion R)ᵐᵒᵖ (Completion R)ᵐᵒᵖ :=
  (N.completionRank hd hreg).injective_op (N.isRankFunction_completionRank hd hreg)
    (N.isVonNeumannRegular_completion hd hreg) (N.isNComplete_completionRank hd hreg)

/-- The completion is directly finite. -/
theorem isDedekindFinite_completion (hreg : IsVonNeumannRegular R) :
    IsDedekindFiniteMonoid (Completion R) :=
  isDedekindFinite (N.isRankFunction_completionRank hd hreg)

end Completion

/-! ## The `N`-completion of a bare ring -/

section WithRank

variable {R : Type u} [Ring R]

/-- The additive group seminorm `N` (Goodearl 16.1(d) and `N (-x) = N x`). -/
def toAddGroupSeminorm (N : PseudoRankFunction R) : AddGroupSeminorm R where
  toFun := N
  map_zero' := N.map_zero
  add_le' := N.add_le
  neg' := N.map_neg

/-- `R` with Goodearl's `N`-pseudometric `d(x, y) = N (x - y)` (p. 282). -/
@[nolint unusedArguments]
def WithRank (_N : PseudoRankFunction R) : Type u := R

namespace WithRank

variable (N : PseudoRankFunction R)

instance : Ring (WithRank N) := inferInstanceAs (Ring R)

noncomputable instance : PseudoMetricSpace (WithRank N) :=
  (N.toAddGroupSeminorm).toSeminormedAddCommGroup.toPseudoMetricSpace

/-- `N` on the synonym. -/
def rank : PseudoRankFunction (WithRank N) := N

theorem dist_eq (x y : WithRank N) : dist x y = rank N (x - y) := by
  let _ : SeminormedAddCommGroup (WithRank N) := (N.toAddGroupSeminorm).toSeminormedAddCommGroup
  exact dist_eq_norm x y

theorem dist_mul_le (a b a' b' : WithRank N) :
    dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  rw [dist_eq, dist_eq, dist_eq]
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by rw [sub_mul, mul_sub]; abel
  rw [this]
  exact ((rank N).add_le _ _).trans
    (add_le_add ((rank N).mul_le_left _ _) ((rank N).mul_le_right _ _))

theorem dist_sub_le (a b a' b' : WithRank N) :
    dist (a - b) (a' - b') ≤ dist a a' + dist b b' := by
  rw [dist_eq, dist_eq, dist_eq]
  have : a - b - (a' - b') = (a - a') - (b - b') := by abel
  rw [this]
  exact (rank N).sub_le _ _

theorem lipschitz_of_dist_le {f : WithRank N × WithRank N → WithRank N}
    (hf : ∀ p q : WithRank N × WithRank N, dist (f p) (f q) ≤ dist p.1 q.1 + dist p.2 q.2) :
    LipschitzWith 2 f := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ (hf p q).trans ?_
  rw [Prod.dist_eq]
  push_cast
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

instance : IsUniformAddGroup (WithRank N) :=
  ⟨(lipschitz_of_dist_le N (fun p q ↦ dist_sub_le N p.1 p.2 q.1 q.2)).uniformContinuous⟩

instance : IsTopologicalRing (WithRank N) where
  continuous_mul :=
    (lipschitz_of_dist_le N (fun p q ↦ dist_mul_le N p.1 p.2 q.1 q.2)).continuous

end WithRank

/-- **Goodearl's `N`-completion** (p. 282) of a ring with a pseudo-rank function. -/
abbrev NCompletion (N : PseudoRankFunction R) : Type u := Completion (WithRank N)

variable (N : PseudoRankFunction R)

/-- The natural extension `N̄` of `N` to the `N`-completion (Goodearl 19.6(b)). -/
noncomputable def ncompletionRank (hreg : IsVonNeumannRegular R) :
    PseudoRankFunction (NCompletion N) :=
  (WithRank.rank N).completionRank (WithRank.dist_eq N) hreg

/-- **Goodearl 19.6**: the `N`-completion of a regular ring is regular, `N̄` is a rank function
on it, and it is complete in the `N̄`-metric. -/
theorem ncompletion_regular_rank (hreg : IsVonNeumannRegular R) :
    IsVonNeumannRegular (NCompletion N) ∧ (N.ncompletionRank hreg).IsRankFunction ∧
      (N.ncompletionRank hreg).IsNComplete :=
  ⟨(WithRank.rank N).isVonNeumannRegular_completion (WithRank.dist_eq N) hreg,
    (WithRank.rank N).isRankFunction_completionRank (WithRank.dist_eq N) hreg,
    (WithRank.rank N).isNComplete_completionRank (WithRank.dist_eq N) hreg⟩

/-- **Goodearl, Theorem 19.7** (p. 285): the `N`-completion of a regular ring is right and left
self-injective. -/
theorem ncompletion_injective (hreg : IsVonNeumannRegular R) :
    Module.Injective (NCompletion N) (NCompletion N) ∧
      Module.Injective (NCompletion N)ᵐᵒᵖ (NCompletion N)ᵐᵒᵖ :=
  ⟨(WithRank.rank N).injective_completion (WithRank.dist_eq N) hreg,
    (WithRank.rank N).injective_completion_op (WithRank.dist_eq N) hreg⟩

end WithRank

end PseudoRankFunction

end DartLean
