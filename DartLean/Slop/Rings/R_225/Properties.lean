module

public import DartLean.Slop.Rings.R_225.Def
public import DartLean.Slop.Rings.R_155.P_150
public import DartLean.Slop.Rings.R_155.ZeroDivisorPair
public import DartLean.Slop.CommutativeAlgebra.ContinuousMapPrimeChain
public import DartLean.Slop.Completion.IdempotentMaximalCompletion
public import DartLean.Slop.Dimension.PiValuationNotCatenary
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.Slop.Regular.DomainNotField
public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-! # Properties of continuous germs -/

namespace DartLean

@[dart_ring_property]
theorem P_1_R_225 : P_1 R_225 := ⟨⟨mul_comm⟩⟩

@[dart_ring_property]
theorem P_10_R_225 : P_10 R_225 := by
  refine ⟨fun a ⟨n, hn⟩ => R_225.val_injective ?_⟩
  obtain ⟨f, _, hf⟩ := R_225.exists_rep a
  have hp := congrArg R_225.val hn
  rw [map_pow, hf, ← Filter.Germ.coe_pow, map_zero] at hp
  exact hf.trans (Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hp).mono
    fun t ht => (pow_eq_zero_iff'.mp (show f t ^ n = 0 from ht)).1))

@[dart_ring_property]
theorem P_23_R_225 : P_23 R_225 := inferInstanceAs (IsLocalRing R_225)

namespace R_225
open Filter Topology
open R_155.Domain

private noncomputable def a : R_225 := ofSmooth (gmk fR fR_smoothNear0)

private theorem a_ne_zero : a ≠ 0 :=
  fun h => gmk_fR_ne_zero (ofSmooth_injective (h.trans (map_zero ofSmooth).symm))

/-- A vanishing germ is the difference of the squares of the square roots of its
positive and negative parts. Both square roots vanish at zero. -/
theorem maximalIdeal_sq :
    IsLocalRing.maximalIdeal R_225 ^ 2 = IsLocalRing.maximalIdeal R_225 := by
  let m := IsLocalRing.maximalIdeal R_225
  rw [pow_two]
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  obtain ⟨f, hf, hrep⟩ := exists_rep x
  have hf0 : f 0 = 0 := by
    have h := (mem_maximalIdeal_iff x).mp hx
    change evalGerm (val x) = 0 at h
    rwa [hrep] at h
  let g : ℝ → ℝ := fun t => Real.sqrt (max (f t) 0)
  let k : ℝ → ℝ := fun t => Real.sqrt (max (-f t) 0)
  have hg : ContinuousNearZero g := hf.mono fun _ h => (h.max continuousAt_const).sqrt
  have hk : ContinuousNearZero k := hf.mono fun _ h => (h.neg.max continuousAt_const).sqrt
  have hgm : mk g hg ∈ m := (mem_maximalIdeal_iff _).mpr (by simp [g, hf0])
  have hkm : mk k hk ∈ m := (mem_maximalIdeal_iff _).mpr (by simp [k, hf0])
  have he : x = mk g hg * mk g hg - mk k hk * mk k hk := by
    apply val_injective
    rw [hrep, map_sub, map_mul, map_mul]
    change (↑f : Germ (𝓝 (0 : ℝ)) ℝ) = ↑g * ↑g - ↑k * ↑k
    rw [← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_sub]
    congr 1
    funext t
    change f t = g t * g t - k t * k t
    rw [← sq, ← sq, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
    rcases le_total (f t) 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
  rw [he]
  exact (m * m).sub_mem (Ideal.mul_mem_mul hgm hgm) (Ideal.mul_mem_mul hkm hkm)

private theorem a_mem_pow (n : ℕ) : a ∈ IsLocalRing.maximalIdeal R_225 ^ n := by
  let m := IsLocalRing.maximalIdeal R_225
  have ha : a ∈ m := (mem_maximalIdeal_iff _).mpr (by
    change fR 0 = 0
    exact expNegInvGlue.zero_of_nonpos le_rfl)
  cases n with
  | zero => simp
  | succ n =>
    have hp (k : ℕ) : m ^ (k + 1) = m := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← pow_two, maximalIdeal_sq]
    rw [hp]
    exact ha

end R_225

@[dart_ring_property]
theorem not_P_143_R_225 : ¬ P_143 R_225 := by
  rintro ⟨_, _, h⟩
  apply R_225.a_ne_zero
  apply h.toIsHausdorff.haus
  intro n
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, ← Ideal.one_eq_top, mul_one] using R_225.a_mem_pow n

/-- `𝔪 = 𝔪²`, so the completion is the residue field. -/
@[dart_ring_property]
theorem P_119_R_225 : P_119 R_225 := P_119_of_maximalIdeal_le_sq R_225.maximalIdeal_sq.ge

/-! ### Calculus with representatives -/

namespace R_225
open Filter Topology

theorem exists_eq_mk (a : R_225) : ∃ (f : ℝ → ℝ) (hf : ContinuousNearZero f), a = mk f hf := by
  obtain ⟨f, hf, h⟩ := exists_rep a
  exact ⟨f, hf, val_injective h⟩

theorem eq_iff {a b : R_225} {f g : ℝ → ℝ} (ha : val a = ↑f) (hb : val b = ↑g) :
    a = b ↔ f =ᶠ[𝓝 0] g := by
  rw [← val_injective.eq_iff, ha, hb]
  exact Germ.coe_eq

theorem eq_zero_iff {a : R_225} {f : ℝ → ℝ} (ha : val a = ↑f) : a = 0 ↔ ∀ᶠ x in 𝓝 0, f x = 0 :=
  eq_iff ha rfl

theorem ContinuousNearZero.of_continuous {f : ℝ → ℝ} (hf : Continuous f) : ContinuousNearZero f :=
  Eventually.of_forall fun _ => hf.continuousAt

/-- The coordinate germ. -/
noncomputable def X : R_225 := mk id (.of_continuous continuous_id)

theorem X_mem_maximalIdeal : X ∈ IsLocalRing.maximalIdeal R_225 := (mem_maximalIdeal_iff _).mpr rfl

/-- A germ vanishing off a countable set is zero. -/
theorem eq_zero_of_countable {f : ℝ → ℝ} {hf : ContinuousNearZero f} {Z : Set ℝ}
    (hZ : Z.Countable) (h : ∀ᶠ x in 𝓝 (0 : ℝ), x ∉ Z → f x = 0) : mk f hf = 0 := by
  obtain ⟨V, hV, hVo, h0⟩ := eventually_nhds_iff.mp (hf.and h)
  refine (eq_zero_iff rfl).mpr (eventually_nhds_iff.mpr ⟨V, fun y hy => ?_, hVo, h0⟩)
  by_contra hfy
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.mp ((hV y hy).1.eventually_ne hfy)
  obtain ⟨z, ⟨hzW, hzV⟩, hzZ⟩ := (hZ.dense_compl ℝ).inter_open_nonempty (W ∩ V)
    (hWo.inter hVo) ⟨y, hyW, hy⟩
  exact hW z hzW ((hV z hzV).2 hzZ)

theorem eq_zero_of_mul_X {y : R_225} (h : y * X = 0) : y = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk y
  exact eq_zero_of_countable (Set.countable_singleton 0) (((eq_zero_iff rfl).mp h).mono fun x hx hx0 =>
    (mul_eq_zero.mp (show f x * x = 0 from hx)).resolve_right hx0)

theorem X_ne_zero : X ≠ 0 := fun h =>
  one_ne_zero (eq_zero_of_mul_X (y := 1) (by rw [h, mul_zero]))

/-- `u = (√u⁺ - √u⁻) √|u|`, and both factors have square `|u|`. -/
theorem exists_eq_mul (u : R_225) : ∃ a b, u = a * b ∧ a ^ 4 = u ^ 2 ∧ b ^ 4 = u ^ 2 := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk u
  have ha : ContinuousNearZero fun x => Real.sqrt (f x) - Real.sqrt (-f x) :=
    hf.mono fun _ h => h.sqrt.sub h.neg.sqrt
  have hb : ContinuousNearZero fun x => Real.sqrt |f x| := hf.mono fun _ h => h.abs.sqrt
  refine ⟨mk _ ha, mk _ hb, (eq_iff rfl rfl).mpr (.of_forall fun x => ?_),
    (eq_iff rfl rfl).mpr (.of_forall fun x => ?_), (eq_iff rfl rfl).mpr (.of_forall fun x => ?_)⟩
  · change f x = (Real.sqrt (f x) - Real.sqrt (-f x)) * Real.sqrt |f x|
    rcases le_total 0 (f x) with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), abs_of_nonneg h, sub_zero,
        Real.mul_self_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, abs_of_nonpos h, zero_sub, neg_mul,
        Real.mul_self_sqrt (neg_nonneg.mpr h), neg_neg]
  · change (Real.sqrt (f x) - Real.sqrt (-f x)) ^ 4 = f x ^ 2
    rcases le_total 0 (f x) with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), sub_zero, pow_mul _ 2 2, Real.sq_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, zero_sub, pow_mul _ 2 2, neg_sq,
        Real.sq_sqrt (neg_nonneg.mpr h), neg_sq]
  · change Real.sqrt |f x| ^ 4 = f x ^ 2
    rw [pow_mul _ 2 2, Real.sq_sqrt (abs_nonneg _), sq_abs]

theorem le_sq_of_isPrime (Q : Ideal R_225) [hQ : Q.IsPrime] : Q ≤ Q ^ 2 := by
  intro u hu
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_eq_mul u
  rw [sq]
  exact Ideal.mul_mem_mul (hQ.mem_of_pow_mem 4 (ha ▸ Q.pow_mem_of_mem hu 2 two_pos))
    (hQ.mem_of_pow_mem 4 (hb ▸ Q.pow_mem_of_mem hu 2 two_pos))

end R_225

/-- The coordinate germ is a regular nonunit. -/
@[dart_ring_property]
theorem not_P_83_left_R_225 : ¬ P_83.left R_225 :=
  not_P_83_of_regular_nonunit (fun _ => R_225.eq_zero_of_mul_X) R_225.X_mem_maximalIdeal

open R_225 in
/-- The annihilator `J` of the germ of `x⁺` is a nonzero proper ideal with `J = J²`, so it is not
finitely generated. -/
@[dart_ring_property]
theorem not_P_87_left_R_225 : ¬ P_87.left R_225 := by
  let g : R_225 := mk (fun x => max x 0) (.of_continuous (by fun_prop))
  let k : R_225 := mk (fun x => min x 0) (.of_continuous (by fun_prop))
  refine not_P_87_left_of_not_fg_leftAnnihilator' (g := g) fun hfg => ?_
  have hmem (u : R_225) : u ∈ leftAnnihilator ({g} : Set R_225) ↔ u * g = 0 :=
    mem_leftAnnihilator_singleton
  have hred : IsReduced R_225 := P_10_R_225
  have hg : g ≠ 0 := fun h => by
    obtain ⟨V, hV, hVo, h0⟩ := eventually_nhds_iff.mp ((eq_zero_iff rfl).mp h)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo 0 h0
    have := hV (ε / 2) (hb (by simp [abs_of_pos hε, hε]))
    rw [max_eq_left (by positivity)] at this
    linarith
  have hk : k ≠ 0 := fun h => by
    obtain ⟨V, hV, hVo, h0⟩ := eventually_nhds_iff.mp ((eq_zero_iff rfl).mp h)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo 0 h0
    have := hV (-(ε / 2)) (hb (by simp [abs_of_pos hε, hε]))
    rw [min_eq_left (by linarith)] at this
    linarith
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson
    (IsLocalRing.maximalIdeal R_225) _ hfg (fun u hu => ?_)
    (IsLocalRing.ringJacobson_eq_maximalIdeal R_225).ge
  · refine hk ((Submodule.mem_bot R_225).mp (hbot ▸ (hmem k).mpr ((eq_zero_iff rfl).mpr ?_)))
    refine .of_forall fun x => ?_
    change min x 0 * max x 0 = 0
    rw [min_mul_max, mul_zero]
  · obtain ⟨a, b, rfl, ha, hb⟩ := exists_eq_mul u
    rw [hmem] at hu
    have key {c : R_225} (hc : c ^ 4 = (a * b) ^ 2) : c * g = 0 := by
      refine eq_zero_of_pow_eq_zero (n := 4) ?_
      rw [mul_pow, hc, show (a * b) ^ 2 * g ^ 4 = (a * b * g) ^ 2 * g ^ 2 by ring, hu]
      ring
    exact Submodule.smul_mem_smul
      ((IsLocalRing.mem_maximalIdeal a).mpr fun h => hg (h.mul_right_eq_zero.mp (key ha)))
      ((hmem b).mpr (key hb))

open R_225 in
/-- The ideals generated by `|x| ^ (1 / 2 ^ n)` form a strictly increasing chain. -/
@[dart_ring_property]
theorem not_P_88_left_R_225 : ¬ P_88.left R_225 := by
  let c (n : ℕ) : R_225 := mk (fun x => |x| ^ ((2 : ℝ) ^ n)⁻¹)
    (.of_continuous (continuous_abs.rpow_const fun _ => Or.inr (by positivity)))
  have hsq (n : ℕ) : c n = c (n + 1) * c (n + 1) := (eq_iff rfl rfl).mpr (.of_forall fun x => by
    change |x| ^ ((2 : ℝ) ^ n)⁻¹ = |x| ^ ((2 : ℝ) ^ (n + 1))⁻¹ * |x| ^ ((2 : ℝ) ^ (n + 1))⁻¹
    rw [← Real.rpow_add_of_nonneg (abs_nonneg x) (by positivity) (by positivity)]
    congr 1
    field_simp
    ring)
  have hm (n : ℕ) : c n ∈ IsLocalRing.maximalIdeal R_225 := (mem_maximalIdeal_iff _).mpr (by
    change |(0 : ℝ)| ^ ((2 : ℝ) ^ n)⁻¹ = 0
    rw [abs_zero, Real.zero_rpow (by positivity)])
  have hne (n : ℕ) : c n ≠ 0 := fun h => X_ne_zero ((eq_zero_iff rfl).mpr
    (((eq_zero_iff rfl).mp h).mono fun x hx =>
      abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg x) (by positivity)).mp hx)))
  refine not_wellFoundedGT_isPrincipal_of_dvd_chain c (fun n => ⟨_, hsq n⟩) fun n ⟨e, he⟩ => ?_
  have hu : IsUnit (1 - c (n + 1) * e) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (c (n + 1) * e)).resolve_left
      fun h => hm (n + 1) (isUnit_of_mul_isUnit_left h)
  refine hne (n + 1) (hu.mul_left_eq_zero.mp ?_)
  rw [hsq n] at he
  linear_combination he

namespace R_225
open Filter Topology

/-- If `b ∈ 𝔪` then `c = -1 / log |b|` lies in `𝔪` and every power of `c` divides `|b|`. -/
theorem exists_forall_pow_dvd {b : R_225} (hb : b ∈ IsLocalRing.maximalIdeal R_225) :
    ∃ c ∈ IsLocalRing.maximalIdeal R_225, ∃ d, d ^ 2 = b ^ 2 ∧ ∀ n : ℕ, c ^ n ∣ d := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk b
  have hf0 : f 0 = 0 := (mem_maximalIdeal_iff _).mp hb
  have hlt : ∀ᶠ x in 𝓝 (0 : ℝ), |f x| < 1 :=
    hf.self_of_nhds.abs.eventually_lt continuousAt_const (by simp [hf0])
  let ψ : ℝ → ℝ := fun t => -(Real.log t)⁻¹
  have hψ {t : ℝ} (ht : |t| < 1) : ContinuousAt ψ t := by
    rcases eq_or_ne t 0 with rfl | h0
    · refine continuousAt_iff_punctured_nhds.mpr ?_
      simpa [ψ] using (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero).neg
    · have : Real.log t ≠ 0 := by
        rw [← Real.log_abs]
        exact (Real.log_neg (abs_pos.mpr h0) ht).ne
      exact ((Real.continuousAt_log h0).inv₀ this).neg
  have hc : ContinuousNearZero fun x => ψ (f x) :=
    (hf.and hlt).mono fun x hx => (hψ hx.2).comp hx.1
  refine ⟨mk _ hc, (mem_maximalIdeal_iff _).mpr (by simp [ψ, hf0]),
    mk (fun x => |f x|) (hf.mono fun _ h => h.abs), (eq_iff rfl rfl).mpr (.of_forall fun x => sq_abs _),
    fun n => ?_⟩
  obtain ⟨u, hu⟩ := CXPrime.exists_expNegInvGlue_eq_pow_mul n
  refine ⟨mk (fun x => u (ψ (f x))) (hc.mono fun x hx => u.continuous.continuousAt.comp hx),
    (eq_iff rfl rfl).mpr (hlt.mono fun x hx => ?_)⟩
  change |f x| = ψ (f x) ^ n * u (ψ (f x))
  rw [← hu]
  rcases eq_or_ne (f x) 0 with h0 | h0
  · simp [h0, ψ]
  · have hlog : Real.log (f x) < 0 := by
      rw [← Real.log_abs]
      exact Real.log_neg (abs_pos.mpr h0) hx
    have hpos : 0 < ψ (f x) := neg_pos.mpr (inv_lt_zero.mpr hlog)
    rw [expNegInvGlue, ite_eq_right hpos.not_ge]
    simp only [ψ, inv_neg, neg_neg, inv_inv]
    exact (Real.exp_log_eq_abs h0).symm

/-- No prime is covered by `𝔪`. -/
theorem exists_between {r : Ideal R_225} [hr : r.IsPrime]
    (hlt : r < IsLocalRing.maximalIdeal R_225) :
    ∃ q : Ideal R_225, q.IsPrime ∧ r < q ∧ q < IsLocalRing.maximalIdeal R_225 := by
  obtain ⟨b, hbm, hbr⟩ := Set.exists_of_ssubset hlt
  obtain ⟨c, hcm, d, hd, hdvd⟩ := exists_forall_pow_dvd hbm
  have hdr : d ∉ r := fun h =>
    hbr (hr.mem_of_pow_mem 2 (hd ▸ r.pow_mem_of_mem h 2 two_pos))
  have hcr : c ∉ r := fun h => hdr (r.mem_of_dvd (by simpa using hdvd 1) h)
  have hdisj : Disjoint ((r ⊔ Ideal.span {d} : Ideal R_225) : Set R_225) (Submonoid.powers c) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨n, rfl⟩
    obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨e, he⟩ := hdvd (n + 1)
    have hu : IsUnit (1 - c * (s * e)) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self (c * (s * e))).resolve_left
        fun h => hcm (isUnit_of_mul_isUnit_left h)
    have h : c ^ n * (1 - c * (s * e)) ∈ r := by
      convert! hp using 1
      rw [he] at hpz
      linear_combination -hpz
    exact hcr (hr.mem_of_pow_mem n
      ((hr.mem_or_mem h).resolve_right fun h' => hr.ne_top (r.eq_top_of_isUnit_mem h' hu)))
  obtain ⟨q, hq, hle, hqc⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  refine ⟨q, hq, lt_of_le_of_ne (le_sup_left.trans hle) fun h => hdr ?_,
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq.ne_top) fun h => ?_⟩
  · rw [h]
    exact hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self d))
  · exact Set.disjoint_left.mp hqc (h ▸ hcm) (Submonoid.mem_powers c)

end R_225

open R_225 in
/-- No prime is covered by `𝔪`, and `𝔪` is not a minimal prime. -/
@[dart_ring_property]
theorem not_P_131_R_225 : ¬ P_131 R_225 := by
  rintro ⟨_, hcat⟩
  have hred : IsReduced R_225 := P_10_R_225
  obtain ⟨p, hp, hXp⟩ : ∃ p : Ideal R_225, p.IsPrime ∧ X ∉ p := by
    by_contra! h
    exact X_ne_zero (nilpotent_iff_mem_prime.mpr h).eq_zero
  refine not_isCatenaryOrder_of_noCover
    (p := (⟨p, hp⟩ : PrimeSpectrum R_225)) (q := ⟨IsLocalRing.maximalIdeal R_225, inferInstance⟩)
    (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) fun h => hXp ?_) (fun r _ hr => ?_) hcat
  · rw [show p = _ from congrArg PrimeSpectrum.asIdeal h]
    exact X_mem_maximalIdeal
  · have := r.isPrime
    obtain ⟨q, hq, h1, h2⟩ := exists_between (r := r.asIdeal) hr
    exact ⟨⟨q, hq⟩, h1, h2⟩

open R_225 Filter Topology in
/-- Given `f ≠ 0`, pick `t k → 0` with `f (t k) ≠ 0` and let `b` be the distance to
`{0} ∪ {t k}`.  A prime `p ∋ b` avoiding `f` is not minimal as `b` is regular, but `p = p²` forces
regular points to be minimal primes. -/
@[dart_ring_property]
theorem not_P_142_R_225 : ¬ P_142 R_225 := by
  have hred : IsReduced R_225 := P_10_R_225
  refine not_P_142_of_dense_singular _ fun a ha => ?_
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk a
  obtain ⟨t, ht, hft⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ x in 𝓝 (0 : ℝ), f x ≠ 0 from fun h => ha ((eq_zero_iff rfl).mpr (by simpa using h)))
  set Z : Set ℝ := insert 0 (Set.range t)
  have hZ : IsClosed Z := ht.isCompact_insert_range.isClosed
  have hZ0 : Z.Nonempty := ⟨0, Set.mem_insert _ _⟩
  let b : R_225 := mk (fun x => Metric.infDist x Z)
    (.of_continuous (Metric.continuous_infDist_pt Z))
  have hdisj : Disjoint ((Ideal.span {b} : Ideal R_225) : Set R_225)
      (Submonoid.powers (mk f hf)) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨n, rfl⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨g, hg', rfl⟩ := exists_eq_mk g
    obtain ⟨k, hk⟩ := (ht.eventually ((eq_iff rfl rfl).mp hg)).exists
    change g (t k) * Metric.infDist (t k) Z = f (t k) ^ n at hk
    rw [Metric.infDist_zero_of_mem (Set.mem_insert_of_mem _ (Set.mem_range_self k)), mul_zero] at hk
    exact pow_ne_zero n (hft k) hk.symm
  obtain ⟨p, hp, hbp, hpf⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  refine ⟨⟨p, hp⟩, fun h => Set.disjoint_left.mp hpf h (Submonoid.mem_powers _), fun hreg => ?_⟩
  have hR : IsRegularLocalRing (Localization.AtPrime p) := hreg
  obtain ⟨y, hyp, hy⟩ := CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes
    (CXPrime.mem_minimalPrimes_of_le_sq (le_sq_of_isPrime p))
    (hbp (Ideal.mem_span_singleton_self b))
  obtain ⟨g, hg, rfl⟩ := exists_eq_mk y
  refine hyp ((eq_zero_of_countable ((Set.countable_range t).insert 0)
    (((eq_zero_iff rfl).mp hy).mono fun x hx hxZ => ?_)) ▸ p.zero_mem)
  exact (mul_eq_zero.mp (show Metric.infDist x Z * g x = 0 from hx)).resolve_left
    ((hZ.notMem_iff_infDist_pos hZ0).mp hxZ).ne'

/-! ### `RING_000225` is Henselian (`PROP_000150`)

The universal polynomial `F(c, t) = ∑ cᵢ tⁱ` is smooth in all variables.  At a simple root `t₀` of
the polynomial with coefficients `c(0)`, the implicit function theorem gives a smooth `ψ` with
`F(c, ψ c) = 0` near `c(0)`, and `x ↦ ψ (c x)` is the required continuous root. -/

section Henselian

open R_225 Filter Topology Polynomial
open scoped ContDiff

/-- **The ring of continuous germs is a Henselian local ring.** -/
@[dart_ring_property]
theorem P_150_R_225 : P_150 R_225 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  refine { (inferInstance : IsLocalRing R_225) with is_henselian := ?_ }
  intro f _ a₀ hf0 hf1
  rw [mem_maximalIdeal_iff] at hf0
  choose rep hrepC hrep using exists_eq_mk
  have hev (a : R_225) : R_225.eval a = rep a 0 := congrArg R_225.eval (hrep a)
  let N := f.natDegree + 1
  let g : ℝ → Fin N → ℝ := fun x i => rep (f.coeff i) x
  let F : (Fin N → ℝ) × ℝ → ℝ := fun p => ∑ i : Fin N, p.1 i * p.2 ^ (i : ℕ)
  let u : (Fin N → ℝ) × ℝ := (g 0, rep a₀ 0)
  let P : ℝ[X] := f.map R_225.eval
  have hPdeg : P.natDegree < N := natDegree_map_le.trans_lt (Nat.lt_succ_self _)
  have hFP (t : ℝ) : F (g 0, t) = P.eval t := by
    rw [eval_eq_sum_range' hPdeg, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_map, hev]
  have hFu : F u = 0 := by
    rw [hFP, eval_map, ← hev, eval₂_hom, hf0]
  have hcd : ContDiffAt ℝ 1 F u := by
    apply ContDiff.contDiffAt
    fun_prop
  have hpn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hd0 : P.derivative.eval (rep a₀ 0) ≠ 0 := by
    rw [derivative_map, eval_map, ← hev, eval₂_hom]
    exact (hf1.map R_225.eval).ne_zero
  have hL1 : (fderiv ℝ F u ∘L .inr ℝ (Fin N → ℝ) ℝ) 1 = P.derivative.eval (rep a₀ 0) := by
    have h1 : HasFDerivAt (fun t => F (u.1, t)) (fderiv ℝ F u ∘L .inr ℝ (Fin N → ℝ) ℝ) u.2 :=
      (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)
    have h2 : HasDerivAt (fun t => F (u.1, t)) (P.derivative.eval (rep a₀ 0)) u.2 := by
      rw [show (fun t => F (u.1, t)) = fun t => P.eval t from funext hFP]
      exact P.hasDerivAt _
    exact (hasFDerivAt_iff_hasDerivAt.mp h1).unique h2
  have hinv : (fderiv ℝ F u ∘L .inr ℝ (Fin N → ℝ) ℝ).IsInvertible :=
    R_155.isInvertible_of_apply_one_ne_zero (hL1 ▸ hd0)
  let ψ := hcd.implicitFunction hpn hinv
  have hψ0 : ψ (g 0) = rep a₀ 0 := hcd.implicitFunction_apply_self hpn hinv
  have hψc : ∀ᶠ c in 𝓝 (g 0), ContinuousAt ψ c :=
    ((hcd.contDiffAt_implicitFunction hpn hinv).eventually (by simp)).mono
      fun _ h => h.continuousAt
  have hψeq : ∀ᶠ c in 𝓝 (g 0), F (c, ψ c) = F u := hcd.eventually_apply_implicitFunction hpn hinv
  have hg : ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt g x :=
    (eventually_all.mpr fun i : Fin N => hrepC (f.coeff i)).mono fun _ h => continuousAt_pi.mpr h
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := hg.self_of_nhds
  have hψg : ContinuousNearZero fun x => ψ (g x) :=
    (hg.and (hgt.eventually hψc)).mono fun x hx => ContinuousAt.comp hx.2 hx.1
  refine ⟨mk _ hψg, val_injective ?_, ?_⟩
  · rw [eval_eq_sum_range' (Nat.lt_succ_self _), Finset.sum_range, map_sum, map_zero]
    have : (∑ i : Fin N, val (f.coeff i * mk _ hψg ^ (i : ℕ)))
        = Germ.coeRingHom (𝓝 (0 : ℝ)) (fun x => F (g x, ψ (g x))) := by
      rw [show (fun x => F (g x, ψ (g x)))
          = ∑ i : Fin N, rep (f.coeff i) * (fun x => ψ (g x)) ^ (i : ℕ) by
        funext x; simp [F, g], map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow]
      congr 1
      exact congrArg val (hrep _)
    exact this.trans (Germ.coe_eq.mpr ((hgt.eventually hψeq).mono fun x hx => hx.trans hFu))
  · rw [mem_maximalIdeal_iff, map_sub, hev a₀, ← hψ0]
    exact sub_self _

end Henselian

end DartLean
