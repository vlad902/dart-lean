module

public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.Rings.R_155.Taylor
public import Mathlib.Order.Filter.FilterProduct
public import DartLean.Slop.Rings.R_155.P_87
public import DartLean.Slop.Products.PiIntegerRegularLocus

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # `RING_000155` is not catenary (`PROP_000131`)

Let `t_k = 1/(k+1)` and `DartLean.PiIntJ1.Uf` a nonprincipal ultrafilter on `ℕ` (`hyperfilter`).  Evaluation along
`(t_k)` modulo `DartLean.PiIntJ1.Uf` is a ring map into the field `ℝ^ℕ/DartLean.PiIntJ1.Uf`, so its kernel
`p_U = {f : f(t_k) = 0 for DartLean.PiIntJ1.Uf-most k}` is prime; it lies strictly inside `𝔪` (`x ∉ p_U`).

**`p_U` has no cover.**  Let `Q ⊋ p_U` be prime and `b ∈ Q \ p_U`.  The germ
`a = ε(b²)` (`ε = expNegInvGlue`) vanishes exactly where `b` does, so `a ∉ p_U`, and
`a = b^{2n}·k_n(b²)` with `k_n(s) = s⁻ⁿ ε(s)` smooth.  Hence `p_U + (a)` misses the multiplicative
set `T = {bⁿ s : s ∉ Q}` (`p + ra = bⁿ s` gives `bⁿ(s − r b^{n+2} c) ∈ p_U`, so `s ∈ Q`), and a
prime `Q' ⊇ p_U + (a)` disjoint from `T` satisfies `p_U < Q' < Q` (`b ∈ T`).

So there is no saturated chain from `p_U` to `𝔪`, against the existence conjunct of
`IsCatenaryOrder`. -/

namespace R_155

open R_155

/-- `t_k = 1/(k+1)`. -/
noncomputable def t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem t_ne_zero (k : ℕ) : t k ≠ 0 := by unfold t; positivity

theorem tendsto_t : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem eventually_U_of_nhds {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∀ᶠ k in (DartLean.PiIntJ1.Uf : Filter ℕ), P (t k) :=
  hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ tendsto_t.eventually h)

/-- Evaluation along `(t_k)` modulo `DartLean.PiIntJ1.Uf`, as a function. -/
noncomputable def evUFun (x : R_155) : Germ (DartLean.PiIntJ1.Uf : Filter ℕ) ℝ := ↑(fun k => rep x (t k))

theorem evUFun_eq {x : R_155} {f : ℝ → ℝ} (hx : gv x = ↑f) :
    evUFun x = ↑(fun k => f (t k)) := by
  have h : rep x =ᶠ[𝓝 0] f := Germ.coe_eq.mp ((coe_rep x).symm.trans hx)
  exact Germ.coe_eq.mpr (eventually_U_of_nhds h)

/-- Evaluation along `(t_k)` modulo `DartLean.PiIntJ1.Uf`. -/
noncomputable def evU : R_155 →+* Germ (DartLean.PiIntJ1.Uf : Filter ℕ) ℝ where
  toFun := evUFun
  map_one' := evUFun_eq (f := fun _ => 1) rfl
  map_zero' := evUFun_eq (f := fun _ => 0) rfl
  map_mul' x y := by
    rw [evUFun_eq (f := rep x * rep y) (by rw [Germ.coe_mul, ← coe_rep, ← coe_rep]; rfl),
      evUFun_eq (coe_rep x), evUFun_eq (coe_rep y)]
    rfl
  map_add' x y := by
    rw [evUFun_eq (f := rep x + rep y) (by rw [Germ.coe_add, ← coe_rep, ← coe_rep]; rfl),
      evUFun_eq (coe_rep x), evUFun_eq (coe_rep y)]
    rfl

/-- `p_U`. -/
noncomputable def pU : Ideal R_155 := RingHom.ker evU

instance : pU.IsPrime := RingHom.ker_isPrime _

theorem mem_pU_iff {x : R_155} {f : ℝ → ℝ} (hx : gv x = ↑f) :
    x ∈ pU ↔ ∀ᶠ k in (DartLean.PiIntJ1.Uf : Filter ℕ), f (t k) = 0 := by
  rw [pU, RingHom.mem_ker]
  change evUFun x = _ ↔ _
  rw [evUFun_eq hx]
  exact Germ.coe_eq

theorem germX_notMem_pU : (germX : R_155) ∉ pU := by
  rw [mem_pU_iff (f := id) rfl]
  intro h
  obtain ⟨k, hk⟩ := h.exists
  exact t_ne_zero k hk

theorem gv_gmk (f : ℝ → ℝ) (hf : SmoothNear0 f) : gv (gmk f hf) = ↑f := rfl
theorem gv_injective : Function.Injective gv := Subtype.val_injective

/-- **`p_U` has no cover.** -/
theorem exists_between {Q : Ideal R_155} [hQ : Q.IsPrime] (hlt : pU < Q) :
    ∃ Q' : Ideal R_155, Q'.IsPrime ∧ pU < Q' ∧ Q' < Q := by
  obtain ⟨b, hbQ, hbp⟩ := IsConcreteLE.exists_of_lt hlt
  set B := rep b with hBdef
  have hBc : SmoothNear0 B := rep_smooth b
  set E : ℝ → ℝ := fun x => expNegInvGlue (B x ^ 2) with hEdef
  have hE : SmoothNear0 E :=
    (hBc.pow 2).contDiff_comp (K := expNegInvGlue) (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))
  set a : R_155 := gmk E hE with ha
  -- `a = b^{2n} c_n`
  have hdiv : ∀ n : ℕ, ∃ c : R_155, a = b ^ (2 * n) * c := by
    intro n
    set K : ℝ → ℝ := fun s => (Polynomial.X ^ n : Polynomial ℝ).eval s⁻¹ * expNegInvGlue s
      with hKdef
    have hK : ContDiff ℝ ∞ K :=
      expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := (⊤ : ℕ∞)) _
    refine ⟨gmk (fun x => K (B x ^ 2)) ((hBc.pow 2).contDiff_comp (K := K) hK), gv_injective ?_⟩
    rw [gv_mul, gv_gmk, gv_gmk]
    change ↑E = (gv b) ^ (2 * n) * _
    rw [coe_rep, ← Germ.coe_pow, ← Germ.coe_mul]
    congr 1
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply, hKdef, hEdef, Polynomial.eval_pow, Polynomial.eval_X]
    rcases (sq_nonneg (B x)).eq_or_lt with h0 | hpos
    · rw [← h0, expNegInvGlue.zero, mul_zero, mul_zero]
    · rw [pow_mul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hpos.ne'), one_mul]
  -- `a ∉ p_U`
  have hap : a ∉ pU := by
    rw [mem_pU_iff (gv_gmk E hE)]
    rw [mem_pU_iff (coe_rep b)] at hbp
    intro h
    apply hbp
    refine h.mono fun k hk => ?_
    have : B (t k) ^ 2 ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp hk
    nlinarith [sq_nonneg (B (t k))]
  -- the multiplicative set `T`
  let T : Submonoid R_155 :=
    { carrier := {y | ∃ n : ℕ, ∃ s ∉ Q, y = b ^ n * s}
      one_mem' := ⟨0, 1, hQ.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, s, hs, rfl⟩ ⟨m, s', hs', rfl⟩
        exact ⟨n + m, s * s', fun h => (hQ.mem_or_mem h).elim hs hs', by ring⟩ }
  have hdisj : Disjoint ((pU ⊔ Ideal.span {a} : Ideal R_155) : Set R_155) T := by
    rw [Set.disjoint_left]
    rintro y hy ⟨n, s, hs, rfl⟩
    obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨c, hc⟩ := hdiv (n + 1)
    have hkey : b ^ n * (s - r * c * b ^ (n + 2)) ∈ pU := by
      have : b ^ n * (s - r * c * b ^ (n + 2)) = p := by
        rw [hc] at hpz
        linear_combination -hpz
      rw [this]; exact hp
    have hbn : b ^ n ∉ pU := fun h => hbp (Ideal.IsPrime.mem_of_pow_mem inferInstance n h)
    have h1 := (Ideal.IsPrime.mem_or_mem inferInstance hkey).resolve_left hbn
    have h2 : r * c * b ^ (n + 2) ∈ Q :=
      Q.mul_mem_left _ (Q.pow_mem_of_mem hbQ _ (by omega))
    apply hs
    have := Q.add_mem (hlt.le h1) h2
    simpa using this
  obtain ⟨Q', hQ', hle, hQ'T⟩ := Ideal.exists_le_prime_disjoint _ T hdisj
  refine ⟨Q', hQ', lt_of_le_of_ne (le_sup_left.trans hle) fun h => hap ?_, ?_⟩
  · rw [h]; exact hle (le_sup_right (a := pU) (Ideal.subset_span rfl))
  · refine lt_of_le_of_ne (fun x hx => ?_) fun h => ?_
    · by_contra hxQ
      exact Set.disjoint_left.mp hQ'T hx ⟨0, x, hxQ, by simp⟩
    · have hbT : b ∈ T := ⟨1, 1, hQ.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, by simp⟩
      exact Set.disjoint_left.mp hQ'T (h ▸ hbQ) hbT

end R_155

open R_155 in
/-- **`RING_000155` is not catenary.** -/
@[dart_ring_property]
theorem not_P_131_R_155 : ¬ P_131 R_155 := by
  rintro ⟨_, hcat⟩
  set P : PrimeSpectrum R_155 := ⟨pU, inferInstance⟩ with hP
  set M : PrimeSpectrum R_155 := ⟨IsLocalRing.maximalIdeal R_155, inferInstance⟩ with hM
  have hPM : P ≤ M := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have hPneM : P ≠ M := fun h => germX_notMem_pU (by
    have : pU = IsLocalRing.maximalIdeal R_155 := congrArg PrimeSpectrum.asIdeal h
    rw [this]; exact R_155.Coherent.germX_mem_maximalIdeal)
  obtain ⟨s, hhead, hlast, hcov⟩ := hcat.1 P M hPM
  have hlen : 0 < s.length := by
    by_contra h0
    apply hPneM
    rw [← hhead, ← hlast]
    simp only [RelSeries.head, RelSeries.last]
    congr 1
    ext; simp; omega
  have hc := hcov ⟨0, hlen⟩
  have h0 : s (Fin.castSucc ⟨0, hlen⟩) = P := hhead
  rw [h0] at hc
  set Q := s (Fin.succ ⟨0, hlen⟩)
  have : Q.asIdeal.IsPrime := Q.isPrime
  obtain ⟨Q', hQ', h1, h2⟩ := exists_between (Q := Q.asIdeal) hc.1
  exact hc.2 (c := ⟨Q', hQ'⟩) h1 h2

end DartLean
