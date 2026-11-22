module

public import DartLean.Slop.Rings.R_37.WeierstrassFactor
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

@[expose] public section

namespace DartLean

open Filter Topology

/-! # The Weierstrass factorization theorem

Every locally finite divisor on `ℂ` with nonnegative multiplicities is the divisor of an entire
function: given `m : ℂ → ℕ` whose support meets every closed ball in a finite set, there is an
entire `f ≠ 0` with `analyticOrderAt f w = m w` for every `w`.

The construction is the classical one.  Enumerate the support (minus `0`) as an injective sequence
`e : ℕ → ℂ` with `‖e n‖ → ∞` (`DartLean.exists_enum_of_locallyFinite`) and form

`G w = ∏' n, E (n + m (e n)) (w / e n) ^ (m (e n))`

out of the elementary factors `E p` of `DartLean/Slop/Rings/R_37/WeierstrassFactor.lean`.  The increasing
genus `p n = n + m (e n)` makes the product converge: on `‖w‖ < R` and for `n` large enough that
`‖e n‖ ≥ 2 R`, the estimate `norm_weierstrassFactor_pow_sub_one_le` gives

`‖E (p n) (w / e n) ^ m (e n) - 1‖ ≤ 4 * m (e n) * (1/2) ^ (n + m (e n) + 1) ≤ 2 * (1/2) ^ n`,

using `k ≤ 2 ^ k` to absorb the multiplicity.  Mathlib's
`Summable.hasProdLocallyUniformlyOn_nat_one_add` turns this majorant into locally uniform
convergence, and `TendstoLocallyUniformlyOn.differentiableOn` makes the limit entire.

Reading off the order at a point `w₀` uses the head/tail split
`∏' n, g n w = (∏ n ∈ range N, g n w) * ∏' n, g (n + N) w`: for `N` large the tail does not vanish
at `w₀` (`Complex.cexp_tsum_eq_tprod`), so it does not contribute, and the head is a finite
product whose orders are given by `analyticOrderAt_weierstrassFactor_div_pow`.

Reference: Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 15.9 (Weierstrass); Conway,
*Functions of One Complex Variable I*, 2nd ed., Chapter VII, Theorem 5.12.
-/

section

open Filter Metric

/-! ### Enumerating a locally finite subset of `ℂ`

The prescribed zero set of a Weierstrass product is an infinite subset `S ⊆ ℂ` meeting every
closed ball in a finite set.  Such a set is countable, hence (being infinite) admits a bijective
enumeration `e : ℕ → ℂ`, and *any* injective enumeration of it automatically has
`‖e n‖ → ∞`, because each sublevel set `{n | ‖e n‖ ≤ R}` is finite.
-/

/-- A sequence in `ℂ` whose every sublevel set of the norm is finite has norms tending to `∞`. -/
theorem tendsto_norm_atTop_of_finite_preimage {e : ℕ → ℂ}
    (h : ∀ R : ℝ, {n | ‖e n‖ ≤ R}.Finite) :
    Tendsto (fun n => ‖e n‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  exact (h R).subset fun n hn => le_of_lt (not_le.mp hn)

/-- An infinite subset of `ℂ` meeting every closed ball in a finite set can be enumerated by `ℕ`,
injectively, with norms tending to infinity. -/
theorem exists_enum_of_locallyFinite {S : Set ℂ}
    (hloc : ∀ R : ℝ, (S ∩ Metric.closedBall 0 R).Finite) (hinf : S.Infinite) :
    ∃ e : ℕ → ℂ, Function.Injective e ∧ Set.range e = S ∧
      Tendsto (fun n => ‖e n‖) atTop atTop := by
  -- `S` is a countable union of finite sets.
  have hcover : S = ⋃ k : ℕ, (S ∩ Metric.closedBall 0 (k : ℝ)) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hz => ?_, fun ⟨_, hk, _⟩ => hk⟩
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    exact ⟨k, hz, hk⟩
  have hcount : S.Countable := by
    rw [hcover]
    exact Set.countable_iUnion fun k => (hloc k).countable
  have : Countable S := hcount.to_subtype
  have : Infinite S := hinf.to_subtype
  obtain ⟨f⟩ : Nonempty (ℕ ≃ S) := nonempty_equiv_of_countable
  refine ⟨fun n => (f n : ℂ), Subtype.val_injective.comp f.injective, ?_, ?_⟩
  · rw [show (fun n => ((f n : S) : ℂ)) = Subtype.val ∘ f from rfl, Set.range_comp,
      f.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  · refine tendsto_norm_atTop_of_finite_preimage fun R => ?_
    have hmem : ∀ n : ℕ, ((f n : S) : ℂ) ∈ S := fun n => (f n).property
    have hset : {n : ℕ | ‖((f n : S) : ℂ)‖ ≤ R}
        = (fun n : ℕ => ((f n : S) : ℂ)) ⁻¹' (S ∩ Metric.closedBall 0 R) := by
      ext n
      simp [hmem n]
    rw [hset]
    exact Set.Finite.preimage
      ((Subtype.val_injective.comp f.injective).injOn) (hloc R)


end


/-! ### Generalities on infinite products of entire functions -/

/-- A nonzero-order point has a nonzero value somewhere: if some `analyticOrderAt f w` is finite
then `f` is not identically zero. -/
theorem exists_ne_zero_of_analyticOrderAt_ne_top {f : ℂ → ℂ} {w : ℂ}
    (h : analyticOrderAt f w ≠ ⊤) : ∃ z, f z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (analyticOrderAt_eq_top.mpr (Eventually.of_forall hc))

/-- The vanishing order of a finite product is the sum of the vanishing orders. -/
theorem analyticOrderAt_finsetProd {ι : Type*} {w : ℂ} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) w) :
    analyticOrderAt (fun z => ∏ i ∈ s, F i z) w = ∑ i ∈ s, analyticOrderAt (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
  | insert a s ha ih =>
      have hFa : AnalyticAt ℂ (F a) w := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ i ∈ s, AnalyticAt ℂ (F i) w := fun i hi =>
        hF i (Finset.mem_insert_of_mem hi)
      have hprod : AnalyticAt ℂ (fun z => ∏ i ∈ s, F i z) w := s.analyticAt_fun_prod hFs
      have hrw : (fun z => ∏ i ∈ insert a s, F i z) = F a * fun z => ∏ i ∈ s, F i z := by
        funext z
        simp [Finset.prod_insert ha]
      rw [hrw, _root_.analyticOrderAt_mul hFa hprod, ih hFs, Finset.sum_insert ha]

/-- The vanishing order of `z ↦ (z - c) ^ k` is `k` at `c` and `0` elsewhere. -/
theorem analyticOrderAt_sub_const_pow (c : ℂ) (k : ℕ) (w : ℂ) :
    analyticOrderAt (fun z => (z - c) ^ k) w = if w = c then (k : ℕ∞) else 0 := by
  by_cases h : w = c
  · subst h
    rw [ite_eq_left rfl, show (fun z : ℂ => (z - w) ^ k) = ((· - w) ^ k) from rfl]
    exact analyticOrderAt_centeredMonomial
  · rw [ite_eq_right h]
    exact analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr h)))

/-- The vanishing order of `z ↦ z ^ k` is `k` at `0` and `0` elsewhere. -/
theorem analyticOrderAt_pow_id (k : ℕ) (w : ℂ) :
    analyticOrderAt (fun z : ℂ => z ^ k) w = if w = 0 then (k : ℕ∞) else 0 := by
  simpa using analyticOrderAt_sub_const_pow 0 k w

/-- **Step 0(a): entirety of an infinite product.**  If each `g n` is entire and the deviations
`g n w - 1` are eventually dominated, uniformly on every ball centred at the origin, by a fixed
summable sequence, then `w ↦ ∏' n, g n w` is entire. -/
theorem differentiable_tprod_of_eventually_norm_sub_one_le {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Differentiable ℂ (g n)) {u : ℕ → ℝ} (hu : Summable u)
    (h : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖g n w - 1‖ ≤ u n) :
    Differentiable ℂ fun w => ∏' n, g n w := by
  intro w₀
  have hopen : IsOpen (Metric.ball (0 : ℂ) (‖w₀‖ + 1)) := Metric.isOpen_ball
  have hmem : w₀ ∈ Metric.ball (0 : ℂ) (‖w₀‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n w => g n w - 1) (K := Metric.ball (0 : ℂ) (‖w₀‖ + 1)) hopen hu (h (‖w₀‖ + 1))
    (fun n => ((hg n).sub_const 1).continuous.continuousOn)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  have hdiff : DifferentiableOn ℂ (fun w => ∏' n, (1 + (g n w - 1)))
      (Metric.ball (0 : ℂ) (‖w₀‖ + 1)) := by
    refine hprod.differentiableOn (Eventually.of_forall fun s => ?_) hopen
    exact DifferentiableOn.fun_finsetProd fun i _ =>
      (((hg i).sub_const 1).const_add 1).differentiableOn
  have hcongr : (fun w => ∏' n, (1 + (g n w - 1))) = fun w => ∏' n, g n w := by
    funext w
    congr 1
    funext n
    ring
  rw [hcongr] at hdiff
  exact hdiff.differentiableAt (hopen.mem_nhds hmem)

/-- **Step 0(b): nonvanishing of an infinite product.**  A product of nonzero complex numbers whose
deviations from `1` are absolutely summable is nonzero. -/
theorem tprod_ne_zero_of_summable_sub_one {g : ℕ → ℂ} (hg0 : ∀ n, g n ≠ 0)
    (hs : Summable fun n => g n - 1) : ∏' n, g n ≠ 0 := by
  have hlog : Summable fun n => Complex.log (g n) :=
    (Complex.summable_log_one_add_of_summable hs).congr fun n => by
      rw [show (1 : ℂ) + (g n - 1) = g n by ring]
  rw [← Complex.cexp_tsum_eq_tprod hg0 hlog]
  exact Complex.exp_ne_zero _

/-- Multipliability from absolute summability of the deviations from `1`. -/
theorem multipliable_of_summable_sub_one {g : ℕ → ℂ} (hs : Summable fun n => g n - 1) :
    Multipliable g :=
  (Complex.multipliable_one_add_of_summable hs).congr fun n => by ring

/-- **Step 0(c): head/tail split of an infinite product.** -/
theorem tprod_eq_prod_range_mul_tprod_add {g : ℕ → ℂ} (N : ℕ)
    (hg : Multipliable fun n => g (n + N)) :
    ∏' n, g n = (∏ n ∈ Finset.range N, g n) * ∏' n, g (n + N) :=
  (Multipliable.prod_mul_tprod_nat_mul' hg).symm

/-! ### The Weierstrass product attached to an enumeration -/

/-- **Step 1: the infinite case.**  Given an injective enumeration `e` of a locally finite set of
nonzero points (`‖e n‖ → ∞`) containing the support of `m`, there is an entire function whose
vanishing order at every point `w` is exactly `m w`. -/
theorem exists_entire_of_enum {m : ℂ → ℕ} {e : ℕ → ℂ} (he : Function.Injective e)
    (he0 : ∀ n, e n ≠ 0) (het : Tendsto (fun n => ‖e n‖) atTop atTop)
    (hsupp : Function.support m ⊆ Set.range e) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ w, analyticOrderAt f w = (m w : ℕ∞) := by
  classical
  set g : ℕ → ℂ → ℂ := fun n w => weierstrassFactor (n + m (e n)) (w / e n) ^ m (e n) with hgdef
  have hgd : ∀ n, Differentiable ℂ (g n) := fun n =>
    (((differentiable_weierstrassFactor (n + m (e n))).comp
      (by fun_prop : Differentiable ℂ fun w : ℂ => w / e n))).pow _
  have hu : Summable fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  -- The uniform estimate on balls.
  have key : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖g n w - 1‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro R
    rcases le_or_gt R 0 with hR | hR
    · filter_upwards with n w hw
      rw [Metric.ball_eq_empty.mpr hR] at hw
      exact absurd hw (Set.notMem_empty w)
    · filter_upwards [het.eventually_ge_atTop (2 * R)] with n hn w hw
      set M : ℕ := m (e n) with hM
      set x : ℝ := ‖w / e n‖ with hx
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hen : (0 : ℝ) < ‖e n‖ := by linarith
      have hxle : x ≤ 1 / 2 := by
        rw [hx, norm_div, div_le_iff₀ hen]
        linarith
      have hx0 : (0 : ℝ) ≤ x := norm_nonneg _
      have hpow : x ^ (n + M + 1) ≤ (1 / 2 : ℝ) ^ (n + M + 1) := by
        exact pow_le_pow_left₀ hx0 hxle _
      have hMb : (M : ℝ) * (1 / 2 : ℝ) ^ M ≤ 1 := by
        have hlt : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
        calc (M : ℝ) * (1 / 2 : ℝ) ^ M ≤ (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M :=
              mul_le_mul_of_nonneg_right hlt.le (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have hkey : (M : ℝ) * x ^ (n + M + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        calc (M : ℝ) * x ^ (n + M + 1) ≤ (M : ℝ) * (1 / 2 : ℝ) ^ (n + M + 1) :=
              mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg M)
          _ = ((M : ℝ) * (1 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (n + 1) := by ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right hMb (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 1) := one_mul _
      have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := by ring
          _ ≤ 1 * (1 / 2) := by linarith
          _ = 1 / 2 := one_mul _
      have hside : (M : ℝ) * x ^ (n + M + 1) ≤ 1 / 2 := le_trans hkey hhalf
      have hbound := norm_weierstrassFactor_pow_sub_one_le (n + M) M (w := w / e n) hxle hside
      calc ‖g n w - 1‖ ≤ 4 * M * x ^ (n + M + 1) := hbound
        _ = 4 * ((M : ℝ) * x ^ (n + M + 1)) := by ring
        _ ≤ 4 * (1 / 2 : ℝ) ^ (n + 1) := by linarith
        _ = 2 * (1 / 2 : ℝ) ^ n := by ring
  -- Pointwise absolute summability of the deviations.
  have hsum : ∀ w : ℂ, Summable fun n => g n w - 1 := by
    intro w
    refine Summable.of_norm_bounded_eventually_nat hu ?_
    filter_upwards [key (‖w‖ + 1)] with n hn
    exact hn w (by simp [Metric.mem_ball, dist_zero_right])
  have hmul : ∀ (w : ℂ) (N : ℕ), Multipliable fun n => g (n + N) w := fun w N =>
    multipliable_of_summable_sub_one ((summable_nat_add_iff N).2 (hsum w))
  -- The product is entire.
  have hG : Differentiable ℂ fun w => ∏' n, g n w :=
    differentiable_tprod_of_eventually_norm_sub_one_le hgd hu key
  refine ⟨fun w => ∏' n, g n w, hG, ?_⟩
  intro w₀
  -- Choose a cut-off `N` beyond which the points `e n` are far from `w₀`.
  obtain ⟨N, hN⟩ := (het.eventually_ge_atTop (2 * (‖w₀‖ + 1))).exists_forall_of_atTop
  have hfar : ∀ n, N ≤ n → e n ≠ w₀ := by
    intro n hn hcon
    have h1 : 2 * (‖w₀‖ + 1) ≤ ‖e n‖ := hN n hn
    rw [hcon] at h1
    have h2 : (0 : ℝ) ≤ ‖w₀‖ := norm_nonneg _
    linarith
  -- The tail.
  have htaild : Differentiable ℂ fun w => ∏' n, g (n + N) w := by
    refine differentiable_tprod_of_eventually_norm_sub_one_le (fun n => hgd (n + N))
      ((summable_nat_add_iff N).2 hu) ?_
    intro R
    exact (tendsto_add_atTop_nat N).eventually (key R)
  have htail0 : (∏' n, g (n + N) w₀) ≠ 0 := by
    refine tprod_ne_zero_of_summable_sub_one (fun n => ?_) ?_
    · refine pow_ne_zero _ (weierstrassFactor_ne_zero_of_ne_one ?_)
      intro hcon
      rw [div_eq_iff (he0 (n + N)), one_mul] at hcon
      exact hfar (n + N) (Nat.le_add_left N n) hcon.symm
    · exact (summable_nat_add_iff N).2 (hsum w₀)
  -- Split off the head.
  have hsplit : (fun w => ∏' n, g n w)
      = (fun w => ∏ n ∈ Finset.range N, g n w) * (fun w => ∏' n, g (n + N) w) := by
    funext w
    exact tprod_eq_prod_range_mul_tprod_add N (hmul w N)
  rw [hsplit, _root_.analyticOrderAt_mul
      ((Finset.range N).analyticAt_fun_prod fun i _ => (hgd i).analyticAt w₀)
      (htaild.analyticAt w₀),
    (analyticOrderAt_eq_zero (f := fun w => ∏' n, g (n + N) w) (z₀ := w₀)).mpr (Or.inr htail0),
      add_zero,
    analyticOrderAt_finsetProd (Finset.range N) g fun i _ => (hgd i).analyticAt w₀]
  -- Each factor contributes its multiplicity, and at most one factor is nonzero.
  have hterm : ∀ n, analyticOrderAt (g n) w₀ = if e n = w₀ then (m (e n) : ℕ∞) else 0 := by
    intro n
    by_cases hn : e n = w₀
    · subst hn
      rw [ite_eq_left rfl]
      exact analyticOrderAt_weierstrassFactor_div_pow (n + m (e n)) (m (e n)) (he0 n)
    · rw [ite_eq_right hn]
      refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
      refine pow_ne_zero _ (weierstrassFactor_ne_zero_of_ne_one ?_)
      intro hcon
      rw [div_eq_iff (he0 n), one_mul] at hcon
      exact hn hcon.symm
  simp only [hterm]
  by_cases hw : w₀ ∈ Set.range e
  · obtain ⟨n₀, rfl⟩ := hw
    have hn₀ : n₀ < N := by
      by_contra hc
      exact hfar n₀ (not_lt.mp hc) rfl
    rw [Finset.sum_eq_single n₀]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (fun hcon => hb (he hcon))]
    · intro hc
      exact absurd (Finset.mem_range.mpr hn₀) hc
  · have hm0 : m w₀ = 0 := by
      by_contra hc
      exact hw (hsupp hc)
    rw [hm0]
    refine Finset.sum_eq_zero fun n _ => ?_
    refine ite_eq_right ?_
    intro hcon
    exact hw ⟨n, hcon⟩

/-! ### The finite case -/

/-- **Step 2: the finite case.**  A finitely supported multiplicity function is realised by a
polynomial. -/
theorem exists_entire_of_finite_support {m : ℂ → ℕ} (hfin : (Function.support m).Finite) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ w, analyticOrderAt f w = (m w : ℕ∞) := by
  classical
  refine ⟨fun z => ∏ c ∈ hfin.toFinset, (z - c) ^ m c, by fun_prop, ?_⟩
  intro w
  rw [analyticOrderAt_finsetProd hfin.toFinset (fun c z => (z - c) ^ m c)
    (fun c _ => by fun_prop)]
  simp only [analyticOrderAt_sub_const_pow]
  rw [Finset.sum_ite_eq hfin.toFinset w fun c => (m c : ℕ∞)]
  by_cases hw : w ∈ hfin.toFinset
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw]
    have : m w = 0 := by
      by_contra hc
      exact hw (hfin.mem_toFinset.mpr hc)
    rw [this]
    simp

/-! ### The Weierstrass factorization theorem -/

/-- **Weierstrass factorization theorem.** Every locally finite divisor on `ℂ` with
nonnegative multiplicities is the divisor of an entire function. -/
theorem exists_entire_of_divisor (m : ℂ → ℕ)
    (hloc : ∀ R : ℝ, (Function.support m ∩ Metric.closedBall 0 R).Finite) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∃ z, f z ≠ 0) ∧ ∀ w, analyticOrderAt f w = (m w : ℕ∞) := by
  classical
  suffices h : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ w, analyticOrderAt f w = (m w : ℕ∞) by
    obtain ⟨f, hf, hord⟩ := h
    refine ⟨f, hf, exists_ne_zero_of_analyticOrderAt_ne_top (w := 0) ?_, hord⟩
    rw [hord 0]
    exact ENat.natCast_ne_top _
  by_cases hfin : (Function.support m).Finite
  · exact exists_entire_of_finite_support hfin
  · rw [Set.not_finite] at hfin
    have hSinf : (Function.support m \ {(0 : ℂ)}).Infinite := hfin.sdiff (Set.finite_singleton 0)
    have hSloc : ∀ R : ℝ, ((Function.support m \ {(0 : ℂ)}) ∩ Metric.closedBall 0 R).Finite :=
      fun R => (hloc R).subset fun z hz => ⟨hz.1.1, hz.2⟩
    obtain ⟨e, hinj, hrange, htend⟩ := exists_enum_of_locallyFinite hSloc hSinf
    have he0 : ∀ n, e n ≠ 0 := by
      intro n hn
      have hmem : e n ∈ Function.support m \ {(0 : ℂ)} := hrange ▸ Set.mem_range_self n
      exact hmem.2 (by simp [hn])
    set m' : ℂ → ℕ := fun w => if w = 0 then 0 else m w with hm'
    have hsupp' : Function.support m' ⊆ Set.range e := by
      rw [hrange]
      intro z hz
      simp only [Function.mem_support, hm'] at hz
      by_cases hz0 : z = 0
      · exact absurd (by simp [hz0]) hz
      · exact ⟨by simpa [hz0] using hz, hz0⟩
    obtain ⟨G, hGd, hGord⟩ := exists_entire_of_enum hinj he0 htend hsupp'
    refine ⟨fun w => w ^ m 0 * G w, by fun_prop, ?_⟩
    intro w
    have hrw : (fun w : ℂ => w ^ m 0 * G w) = (fun w : ℂ => w ^ m 0) * G := rfl
    rw [hrw, _root_.analyticOrderAt_mul (by fun_prop) (hGd.analyticAt w), hGord w,
      analyticOrderAt_pow_id]
    by_cases hw : w = 0
    · subst hw
      simp [hm']
    · rw [ite_eq_right hw]
      simp [hm', hw]

/-- **Weierstrass factorization, sequence form.**  Given an injective sequence `z` with
`‖z n‖ → ∞` and prescribed multiplicities `μ`, there is a nonzero entire function vanishing to
order exactly `μ n` at `z n`. -/
theorem exists_entire_prescribed_orders (z : ℕ → ℂ) (hz : Function.Injective z)
    (hzt : Tendsto (fun n => ‖z n‖) atTop atTop) (μ : ℕ → ℕ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∃ w, f w ≠ 0) ∧
      ∀ n, analyticOrderAt f (z n) = (μ n : ℕ∞) := by
  classical
  set m : ℂ → ℕ := fun w => if h : ∃ n, z n = w then μ h.choose else 0 with hmdef
  have hm : ∀ n, m (z n) = μ n := by
    intro n
    have h : ∃ k, z k = z n := ⟨n, rfl⟩
    simp only [hmdef, dite_eq_left h]
    exact congrArg μ (hz h.choose_spec)
  have hmsupp : Function.support m ⊆ Set.range z := by
    intro w hw
    simp only [Function.mem_support, hmdef] at hw
    by_cases h : ∃ n, z n = w
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, hn⟩
    · exact absurd (by simp [h]) hw
  have hloc : ∀ R : ℝ, (Function.support m ∩ Metric.closedBall 0 R).Finite := by
    intro R
    have hfin : {n : ℕ | ‖z n‖ ≤ R}.Finite := by
      have h := hzt.eventually_gt_atTop R
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
      exact h.subset fun n hn => not_lt.mpr hn
    refine (hfin.image z).subset ?_
    rintro w ⟨hw1, hw2⟩
    obtain ⟨n, rfl⟩ := hmsupp hw1
    exact ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hw2, rfl⟩
  obtain ⟨f, hf, hf0, hord⟩ := exists_entire_of_divisor m hloc
  exact ⟨f, hf, hf0, fun n => by rw [hord (z n), hm n]⟩

end DartLean
