module

public import DartLean.Slop.Completion.AdicCompletionSection
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import DartLean.Slop.Rings.R_155.Taylor
public import DartLean.Slop.Rings.R_155.Subsets
public import DartLean.Slop.Excellence.DenseSingularLocus
public import Mathlib.Topology.Algebra.Module.Cardinality
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Analysis.Real.Cardinality
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Rings.R_155.P_87
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_100222.Def
public import DartLean.Slop.Rings.R_155.P_131
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # `R_155`: ring-property facts

Proofs of `P_m` facts about `R_155` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000155`: `R_155` is a subring
of the commutative germ ring `Filter.Germ (𝓝 0) ℝ`. -/
@[dart_ring_property]
theorem P_1_R_155 : P_1 R_155 := by
  dsimp [P_1, R_155]
  infer_instance

end

section

/-- **`RING_000155` is not co-Hopfian (`PROP_000083`, lacks)**: the germ `x` of the identity is a
nonzerodivisor (`germX_mul_eq_zero`) but not a unit (`R_155.Coherent.germX_not_isUnit`; it vanishes at `0`). -/
@[dart_ring_property]
theorem not_P_83_left_R_155 : ¬ P_83.left R_155 := by
  intro h
  change ∀ x : ↥germSmooth, (∀ y : ↥germSmooth, y * x = 0 → y = 0) → IsUnit x at h
  exact R_155.Coherent.germX_not_isUnit (h germX fun y hy => germX_mul_eq_zero (by rw [mul_comm]; exact hy))

end

section

open Filter Topology Real
open scoped ContDiff

/-! ### `RING_000155` = `C^∞_0(ℝ)` fails ACC on principal ideals (`PROP_000088`)

DART records `PROP_000088` as false on the left with no reason text.  The witness used here is the
scaling family of *flat* functions

  `flatₐ(x) = expNegInvGlue (a·x)`, i.e. `e^{−1/(a x)}` for `x > 0` and `0` for `x ≤ 0`  `(a > 0)`.

Its multiplicative structure is the harmonic law

  `flatₐ · flat_b = flat_{ab/(a+b)}`  (`flat_mul`),  since `1/(ax) + 1/(bx) = (a+b)/(abx)`,

so `flat_{n+1} = flat_{n+2} · flat_{(n+1)(n+2)}`: the principal ideals `(flat_{n+1})` **ascend**.

Strictness is a growth argument, not an order-of-vanishing one (all these germs are flat at `0`,
so no Taylor-coefficient obstruction is available): if `flat_{n+2} = flat_{n+1} · r` near `0`, then
for small `x > 0`

  `r(x) = e^{1/((n+1)(n+2)x)} ≥ 1/((n+1)(n+2)x) → ∞`,

while `r` is continuous at `0` and therefore bounded near `0`.

`not_wellFoundedGT_isPrincipal_of_dvd_chain` (`DartLean/Slop/Divisibility/ACCPChain.lean`) turns the chain into
the failure of `P_88`. -/

namespace R_155

/-- `flatₐ(x) = e^{−1/(a x)}` for `x > 0`, `0` for `x ≤ 0`. -/
noncomputable def flat (a : ℝ) : ℝ → ℝ := fun x => expNegInvGlue (a * x)

theorem flat_smoothNear0 (a : ℝ) : SmoothNear0 (flat a) :=
  SmoothNear0.of_contDiff ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id))

theorem flat_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : flat a x = exp (-(a * x)⁻¹) := by
  rw [flat, expNegInvGlue, ite_eq_right (not_le.mpr (by positivity))]

theorem flat_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) : flat a x = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hx)

/-- **The harmonic multiplication law.** -/
theorem flat_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    flat a * flat b = flat (a * b / (a + b)) := by
  have hab : 0 < a * b / (a + b) := by positivity
  funext x
  simp only [Pi.mul_apply]
  rcases le_or_gt x 0 with hx | hx
  · rw [flat_of_nonpos ha hx, zero_mul, flat_of_nonpos hab hx]
  · rw [flat_of_pos ha hx, flat_of_pos hb hx, flat_of_pos hab hx, ← Real.exp_add]
    congr 1
    have hax : a * x ≠ 0 := by positivity
    have hbx : b * x ≠ 0 := by positivity
    have hx' : x ≠ 0 := hx.ne'
    field_simp
    ring

/-- `aₙ = flat_{n+1}`, as an element of the germ ring. -/
noncomputable def chain (n : ℕ) : ↥germSmooth := gmk (flat ((n : ℝ) + 1)) (flat_smoothNear0 _)

theorem gmk_congr {f g : ℝ → ℝ} (hf : SmoothNear0 f) (hg : SmoothNear0 g)
    (h : f = g) : gmk f hf = gmk g hg := by subst h; rfl

theorem chain_dvd (n : ℕ) : chain (n + 1) ∣ chain n := by
  refine ⟨gmk (flat (((n : ℝ) + 1) * ((n : ℝ) + 2))) (flat_smoothNear0 _), ?_⟩
  rw [chain, chain, DartLean.R_155.Coherent.gmk_mul']
  refine gmk_congr _ _ ?_
  have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  rw [flat_mul hpos1 hpos2]
  congr 1
  push_cast
  rw [eq_div_iff (by positivity)]
  ring

/-- The strictness step: `flat_{n+2}` is not a multiple of `flat_{n+1}`. -/
theorem chain_not_dvd (n : ℕ) : ¬ chain n ∣ chain (n + 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨R, hR, hRr⟩ := germSmooth_exists_rep r
  set c : ℝ := (n : ℝ) + 1 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : 0 < c + 1 := by linarith
  -- turn the divisibility into an eventual pointwise identity
  have hcoe : ((flat (c + 1) : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ)
      = ((flat c * R : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) := by
    have h1 := congrArg (Subtype.val) hr
    rw [chain, chain] at h1
    simp only [coe_gmk] at h1
    rw [show (((n : ℕ) + 1 : ℕ) : ℝ) + 1 = c + 1 by rw [hc]; push_cast; ring] at h1
    rw [h1]
    change (gmk (flat c) (flat_smoothNear0 c) : Germ (𝓝 (0 : ℝ)) ℝ) * (r : Germ (𝓝 (0 : ℝ)) ℝ) = _
    rw [coe_gmk, hRr, ← Germ.coe_mul]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), flat (c + 1) x = flat c x * R x := Germ.coe_eq.mp hcoe
  -- `R` is bounded near `0`
  have hbdd : ∀ᶠ x in 𝓝 (0 : ℝ), |R x| < |R 0| + 1 := by
    have := Metric.tendsto_nhds.mp hR.continuousAt 1 one_pos
    filter_upwards [this] with x hx
    have : |R x - R 0| < 1 := by simpa [Real.dist_eq] using hx
    have h2 := abs_sub_abs_le_abs_sub (R x) (R 0)
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hbdd)
  -- the growth constant
  set B : ℝ := |R 0| + 1 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  set K : ℝ := 1 / (c * (c + 1)) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKB : (0 : ℝ) < K / B := by positivity
  have hmin : (0 : ℝ) < min ε (K / B) := lt_min hε hKB
  set x : ℝ := min ε (K / B) / 2 with hxdef
  have hx0 : 0 < x := by rw [hxdef]; linarith
  have hxε : x < ε := by
    have h1 : min ε (K / B) ≤ ε := min_le_left _ _
    rw [hxdef]; linarith
  have hxK : x < K / B := by
    have h1 : min ε (K / B) ≤ K / B := min_le_right _ _
    rw [hxdef]; linarith
  obtain ⟨heq, hbd⟩ := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxε)
  -- evaluate: `e^{-1/((c+1)x)} = e^{-1/(cx)} · R x`, so `R x = e^{K/x}`
  rw [flat_of_pos hc1 hx0, flat_of_pos hc0 hx0] at heq
  have hexp : exp (K / x) = R x := by
    have hne : exp (-(c * x)⁻¹) ≠ 0 := (Real.exp_pos _).ne'
    have : exp (-((c + 1) * x)⁻¹) / exp (-(c * x)⁻¹) = R x := by
      rw [heq]; field_simp
    rw [← Real.exp_sub] at this
    rw [← this]
    congr 1
    have hxne : x ≠ 0 := hx0.ne'
    have hcne : c ≠ 0 := hc0.ne'
    have hc1ne : c + 1 ≠ 0 := hc1.ne'
    rw [hK]
    field_simp
    ring
  -- but `e^{K/x} ≥ K/x > B > |R x|`
  have hgrow : B < exp (K / x) := by
    have h1 : B < K / x := by
      rw [lt_div_iff₀ hx0]
      rw [lt_div_iff₀ hB0] at hxK
      linarith [hxK]
    have h2 : K / x ≤ exp (K / x) := by
      have := Real.add_one_le_exp (K / x)
      linarith
    linarith
  rw [hexp] at hgrow
  have : |R x| < B := hbd
  have h3 : R x ≤ |R x| := le_abs_self _
  linarith

end R_155

/-- **`PROP_000088` ("ACC principal") fails for `RING_000155`.** -/
@[dart_ring_property]
theorem not_P_88_left_R_155 : ¬ P_88.left R_155 := by
  unfold R_155
  exact not_wellFoundedGT_isPrincipal_of_dvd_chain R_155.chain
    R_155.chain_dvd R_155.chain_not_dvd

end

section

open Filter Topology
open scoped ContDiff

/-! ### `RING_000155` fails DCC on annihilators (`PROP_000090`)

The open intervals `J_j = (1/(j+2), 1/(j+1))` are pairwise disjoint and accumulate at `0`.  For
each `n` the open set `U_n = ⋃_k J_{⟪n,k⟫}` (Cantor pairing) still accumulates at `0`, and the
`U_n` are pairwise disjoint.  A smooth `φ_n` with support exactly `U_n`
(`IsOpen.exists_contDiff_support_eq`) gives germs with `φ_m φ_n = 0` for `m ≠ n` but `φ_n² ≠ 0`,
so `ann{φ_1, …, φ_n}` decreases strictly (`R_100222.not_P_90_of_orth`). -/

namespace R_155.DCC

/-- The interval `J_j = (1/(j+2), 1/(j+1))`. -/
noncomputable def J (j : ℕ) : Set ℝ := Set.Ioo (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))

theorem J_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (J i) (J j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  rw [Set.disjoint_left]
  rintro x ⟨hx1, -⟩ ⟨-, hx4⟩
  have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) := by
    have : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    exact one_div_le_one_div_of_le (by positivity) this
  linarith

/-- `U_n = ⋃_k J_{⟪n,k⟫}`. -/
noncomputable def U (n : ℕ) : Set ℝ := ⋃ k, J (Nat.pair n k)

theorem isOpen_U (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_Ioo

theorem U_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (U m) (U n) := by
  rw [U, U, Set.disjoint_iUnion_left]
  intro k
  rw [Set.disjoint_iUnion_right]
  intro k'
  exact J_disjoint fun he => h (Nat.pair_eq_pair.mp he).1

theorem exists_mem_U (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ U n, |x| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set j := Nat.pair n k
  have hj : (k : ℝ) ≤ j := by exact_mod_cast Nat.right_le_pair n k
  refine ⟨(1 / ((j : ℝ) + 2) + 1 / ((j : ℝ) + 1)) / 2, Set.mem_iUnion.mpr ⟨k, ?_⟩, ?_⟩
  · have : 1 / ((j : ℝ) + 2) < 1 / ((j : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have h1 : 1 / ((j : ℝ) + 2) < 1 / ((j : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : 1 / ((j : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hk
      nlinarith
    rw [abs_of_pos (by positivity)]
    linarith

/-- A smooth function with support exactly `U_n`. -/
theorem exists_φ (n : ℕ) : ∃ φ : ℝ → ℝ, Function.support φ = U n ∧ ContDiff ℝ ∞ φ := by
  obtain ⟨φ, h1, h2, -⟩ := (isOpen_U n).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  exact ⟨φ, h1, h2⟩

/-- The chosen smooth function. -/
noncomputable def φ (n : ℕ) : ℝ → ℝ := (exists_φ n).choose

theorem support_φ (n : ℕ) : Function.support (φ n) = U n := (exists_φ n).choose_spec.1

theorem contDiff_φ (n : ℕ) : ContDiff ℝ ∞ (φ n) := (exists_φ n).choose_spec.2

/-- Its germ. -/
noncomputable def g (n : ℕ) : R_155 := gmk (φ n) (SmoothNear0.of_contDiff (contDiff_φ n))

theorem g_mul_g {m n : ℕ} (h : m ≠ n) : g n * g m = 0 := by
  refine Subtype.ext ?_
  change ((φ n * φ m : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ)
  congr 1
  funext x
  by_contra hx
  simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero, not_or] at hx
  have hn : x ∈ U n := support_φ n ▸ hx.1
  have hm : x ∈ U m := support_φ m ▸ hx.2
  exact Set.disjoint_left.mp (U_disjoint h) hm hn

theorem g_mul_self (n : ℕ) : g n * g n ≠ 0 := by
  intro h0
  have h1 : ((φ n * φ n : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) :=
    congrArg Subtype.val h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (Germ.coe_eq.mp h1)
  obtain ⟨x, hxU, hx⟩ := exists_mem_U n hε
  have := hball (show dist x 0 < ε by rwa [Real.dist_eq, sub_zero])
  simp only [Pi.mul_apply, Pi.zero_apply, mul_self_eq_zero] at this
  exact (support_φ n ▸ hxU : x ∈ Function.support (φ n)) this

end R_155.DCC

/-- **`RING_000155` fails DCC on (right) annihilators.** -/
@[dart_ring_property]
theorem not_P_90_right_R_155 : ¬ P_90.right R_155 := fun h =>
  R_100222.not_P_90_of_orth R_155.DCC.g R_155.DCC.g (fun _ _ hmn => R_155.DCC.g_mul_g hmn)
    R_155.DCC.g_mul_self
    ((RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h)

end

section

open Filter Topology
open scoped ContDiff

/-! ### `RING_000155` is analytically normal (`PROP_000119`)

The maximal ideal is `𝔪 = (x)` (`R_155_maximalIdeal_eq`, Hadamard).  The Taylor map
`R_155 → ℝ⟦X⟧` (`R_155.taylor`) sends `x ↦ X`, its constant coefficient is evaluation at
`0` (onto `ℝ`, with kernel `𝔪 = (x)`), so `AdicCompletionSection.equiv` identifies the
`𝔪`-adic completion with `ℝ⟦X⟧`, an integrally closed domain, hence a normal ring.  (Borel's
lemma — surjectivity of the Taylor map — is not needed.) -/

namespace R_155

theorem constantCoeff_taylor_surjective (b : ℝ) :
    ∃ a : R_155, PowerSeries.constantCoeff (taylor a) = b :=
  ⟨gmk (fun _ => b) (SmoothNear0.const b), constantCoeff_taylor (f := fun _ => b) rfl⟩

theorem mem_span_of_constantCoeff_taylor (a : R_155)
    (ha : PowerSeries.constantCoeff (taylor a) = 0) : a ∈ Ideal.span {(germX : R_155)} := by
  rw [← R_155.Coherent.R_155_maximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have h1 : a * (↑w⁻¹ : R_155) = 1 := by rw [← hw]; exact w.mul_inv
  have h2 := congrArg PowerSeries.constantCoeff (congrArg taylor h1)
  rw [map_mul, map_mul, ha, zero_mul, map_one, map_one] at h2
  exact zero_ne_one h2

/-- The `𝔪`-adic completion of `R_155` is `ℝ⟦X⟧`. -/
noncomputable def completionEquiv :
    AdicCompletion (IsLocalRing.maximalIdeal R_155) R_155 ≃+* PowerSeries ℝ := by
  rw [R_155.Coherent.R_155_maximalIdeal_eq]
  exact AdicCompletionSection.equiv (φ := taylor) (f := (germX : R_155)) taylor_germX
    constantCoeff_taylor_surjective mem_span_of_constantCoeff_taylor

end R_155

/-- **`RING_000155` is analytically normal.** -/
@[dart_ring_property]
theorem P_119_R_155 : P_119 R_155 :=
  ⟨⟨⟨mul_comm⟩⟩, inferInstance,
    DartLean.IsNormalRing.of_ringEquiv' R_155.completionEquiv.symm
      (isNormalRing_of_isIntegrallyClosed (PowerSeries ℝ))⟩

end

section

open Filter Topology
open scoped ContDiff

/-! ### `RING_000155` is not J-0 (`PROP_000142`)

Let `f ≠ 0` with smooth representative `F`.  Choose `t_k → 0` with `F(t_k) ≠ 0` and a smooth
`B ≥ 0` vanishing exactly on the closed countable set `Z = {0} ∪ {t_k}`
(`IsOpen.exists_contDiff_support_eq`).  No power of `f` lies in `(b)` (evaluate at `t_k`), so some
prime `p ∋ b` avoids `f` (`Ideal.exists_le_prime_disjoint`).

`R_p` is not Noetherian: the germ `a` of `ε ∘ B` (`ε = expNegInvGlue`, flat at `0`) satisfies
`a = bⁿ · (k_n ∘ B)` with `k_n(s) = s⁻ⁿ ε(s)` smooth, so `a ∈ pⁿ` for all `n`, and Krull's
intersection theorem would give `s a = 0` with `s ∉ p`.  But `ε(B(x)) > 0` off `Z`, so `s`
vanishes off the countable set `Z` near `0`, hence (continuity) near `0`: `s = 0 ∈ p`.
`not_P_142_of_dense_singular` concludes. -/

namespace R_155

open R_155

/-- A function smooth at `0` that vanishes near `0` off a countable set vanishes near `0`. -/
theorem eventually_zero_of_countable {S : ℝ → ℝ} (hS : ContDiffAt ℝ ∞ S 0) {Z : Set ℝ}
    (hZ : Z.Countable) (h : ∀ᶠ x in 𝓝 (0 : ℝ), x ∉ Z → S x = 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), S x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), ContinuousAt S y :=
    ((hS.of_le (by exact_mod_cast le_top : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually
      (by simp)).mono fun y hy => hy.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h)
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun y hy => ?_⟩
  by_contra hSy
  obtain ⟨V, hVsub, hVo, hyV⟩ := eventually_nhds_iff.mp ((hball y hy).1.eventually_ne hSy)
  obtain ⟨z, ⟨hzV, hzB⟩, hzZ⟩ := (hZ.dense_compl ℝ).inter_open_nonempty (V ∩ Metric.ball 0 δ)
    (hVo.inter Metric.isOpen_ball) ⟨y, hyV, hy⟩
  exact hVsub z hzV ((hball z hzB).2 hzZ)

theorem gv_pow (x : R_155) (n : ℕ) : gv (x ^ n) = gv x ^ n := rfl

end R_155

open R_155 R_155 in
/-- **`RING_000155` is not J-0.** -/
@[dart_ring_property]
theorem not_P_142_R_155 : ¬ P_142 R_155 := by
  refine not_P_142_of_dense_singular _ fun f hf => ?_
  set F := rep f with hFdef
  have hFne : ∃ᶠ x in 𝓝 (0 : ℝ), F x ≠ 0 := by
    intro hev
    apply hf
    refine DartLean.R_155.gv_injective ?_
    change gv f = ↑(0 : ℝ → ℝ)
    rw [coe_rep]
    exact Germ.coe_eq.mpr (hev.mono fun x hx => by simpa using hx)
  have hseq : ∀ k : ℕ, ∃ x : ℝ, |x| < 1 / ((k : ℝ) + 1) ∧ F x ≠ 0 := fun k => by
    obtain ⟨x, hx1, hx2⟩ := (hFne.and_eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))).exists
    exact ⟨x, by simpa [Real.dist_eq] using hx2, hx1⟩
  choose t ht using hseq
  have htend : Tendsto t atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact (ht k).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  set Z : Set ℝ := insert 0 (Set.range t) with hZdef
  have hZc : IsClosed Z := htend.isCompact_insert_range.isClosed
  have hZcount : Z.Countable := (Set.countable_range t).insert 0
  obtain ⟨B, hBsupp, hBsmooth, hBrange⟩ :=
    hZc.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hB0 : ∀ x, B x = 0 ↔ x ∈ Z := fun x => by
    rw [← Function.notMem_support, hBsupp, Set.mem_compl_iff, not_not]
  have hBnn : ∀ x, 0 ≤ B x := fun x => (hBrange ⟨x, rfl⟩).1
  have hBc : SmoothNear0 B := SmoothNear0.of_contDiff hBsmooth
  set b : R_155 := gmk B hBc with hb
  -- No power of `f` lies in `(b)`.
  have hdisj : Disjoint ((Ideal.span {b} : Ideal R_155) : Set R_155) (Submonoid.powers f) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨n, rfl⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
    have hgerm : ((rep g * B : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(F ^ n) := by
      rw [Germ.coe_mul, Germ.coe_pow, ← coe_rep, hFdef, ← coe_rep, ← DartLean.R_155.gv_gmk B hBc,
        ← gv_mul, ← gv_pow]
      exact congrArg gv hg
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), rep g x * B x = F x ^ n :=
      (Germ.coe_eq.mp hgerm).mono fun x hx => by simpa using hx
    obtain ⟨k, hk⟩ := (htend.eventually hev).exists
    rw [(hB0 _).mpr (Or.inr ⟨k, rfl⟩), mul_zero] at hk
    exact (ht k).2 (pow_eq_zero_iff'.mp hk.symm).1
  obtain ⟨p, hp, hbp, hpdisj⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  have hfp : f ∉ p := fun h => Set.disjoint_left.mp hpdisj h (Submonoid.mem_powers f)
  refine ⟨⟨p, hp⟩, hfp, fun hreg => ?_⟩
  have hR : IsRegularLocalRing (Localization.AtPrime p) := hreg
  -- The flat germ `a = ε ∘ B` lies in every power of `p`.
  set E : ℝ → ℝ := fun x => expNegInvGlue (B x) with hEdef
  have hE : SmoothNear0 E :=
    SmoothNear0.of_contDiff ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp hBsmooth)
  set a : R_155 := gmk E hE with ha
  have hapow : ∀ n : ℕ, a ∈ (Ideal.span {b}) ^ n := by
    intro n
    set K : ℝ → ℝ := fun s => (Polynomial.X ^ n : Polynomial ℝ).eval s⁻¹ * expNegInvGlue s
      with hKdef
    have hK : ContDiff ℝ ∞ K :=
      expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := (⊤ : ℕ∞)) _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨gmk (K ∘ B) (SmoothNear0.of_contDiff (hK.comp hBsmooth)), DartLean.R_155.gv_injective ?_⟩
    rw [gv_mul, gv_pow, DartLean.R_155.gv_gmk, DartLean.R_155.gv_gmk, DartLean.R_155.gv_gmk, ← Germ.coe_pow, ← Germ.coe_mul]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.pow_apply, hKdef, hEdef, Polynomial.eval_pow,
      Polynomial.eval_X]
    rcases (hBnn x).eq_or_lt with h0 | hpos
    · rw [← h0, expNegInvGlue.zero, mul_zero, zero_mul]
    · rw [inv_pow, mul_assoc, mul_comm (expNegInvGlue (B x)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero n hpos.ne'), one_mul]
  have hmem : algebraMap R_155 (Localization.AtPrime p) a
      ∈ ⨅ n, (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hbp (Ideal.subset_span rfl)))) n (hapow n))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at hmem
  obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ a).mp hmem
  apply hs
  have hS0 : s = 0 := by
    have hgerm : ((rep s * E : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by
      rw [Germ.coe_mul, ← coe_rep, ← DartLean.R_155.gv_gmk E hE, ← gv_mul]
      exact congrArg gv hsa
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x ∉ Z → rep s x = 0 :=
      (Germ.coe_eq.mp hgerm).mono fun x hx hxZ => by
        have hBx : 0 < B x := lt_of_le_of_ne (hBnn x) fun h => hxZ ((hB0 x).mp h.symm)
        exact (mul_eq_zero.mp hx).resolve_right (expNegInvGlue.pos_of_pos hBx).ne'
    refine DartLean.R_155.gv_injective ?_
    rw [coe_rep]
    exact Germ.coe_eq.mpr (eventually_zero_of_countable (rep_contDiffAt s) hZcount hev)
  rw [hS0]
  exact p.zero_mem

end

section

open Filter Topology

/-- **`RING_000155` is not countable (`PROP_000149`, lacks)**: the constant germs embed `ℝ`. -/
@[dart_ring_property]
theorem not_P_149_R_155 : ¬ P_149 R_155 := by
  intro h
  change Countable ↥germSmooth at h
  let g : ℝ → ↥germSmooth := fun r => gmk (fun _ => r) (SmoothNear0.const r)
  have hg : Function.Injective g := by
    intro r s hrs
    have h1 := congrArg (fun x : ↥germSmooth => (x : Germ (𝓝 (0 : ℝ)) ℝ)) hrs
    simp only [g, coe_gmk] at h1
    exact (Germ.coe_eq.mp h1).self_of_nhds
  exact not_countable (α := ℝ) hg.countable

end

/-- **`PROP_000073` (nonsingular) for `RING_000155`**, on the right. -/
@[dart_ring_property]
theorem P_73_right_R_155 : P_73.right R_155 :=
  isLeftNonsingular_of_isReduced inferInstance

end DartLean
