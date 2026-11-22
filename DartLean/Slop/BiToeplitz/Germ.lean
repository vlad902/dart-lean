module

public import DartLean.Slop.BiToeplitz.Triangular

@[expose] public section

/-! # The bi-Toeplitz model, part 5: symbols and the Germ Lemma

Continuation of `DartLean/Slop/BiToeplitz/Triangular.lean`, towards the counterexample to `MP_5 P_46`
(P. V. Danchev and J. Šter, *Generalizing π-regular rings*, Taiwanese J. Math. **19**(6) (2015)
1577–1592, Example 3.3(2)).  Sources: `mp5_p46_pass2/decisive/NOTES.txt` §2,
`mp5_p46_pass2/ref_final/NOTES.txt` item 4.

## Symbols

Instead of a ring hom `σ : 𝒜 → K(t)` we use the existential predicate
`ChiData.HasSymbol q a b` ("`q` has symbol `a / b`", `b ≠ 0`): for every *test pair* `(u, v)`
(`v ≠ 0`, standing for `ρ = u / v ∈ K(t)`), eventually in `k`

* (P1) `q (ρ ξ_k) = (a/b) ρ ξ_k`, i.e. `q k (toV (u * (ξ_k / v))) = toV (a * u * (ξ_k / (b * v)))`;
* (P2) `μ_{ρ ψ_k} ∘ q = μ_{(a/b) ρ ψ_k}`, i.e.
  `μ k (u * (ψ_k / v)) ∘ₗ q k = μ k (a * u * (ψ_k / (b * v)))`.

(Since every fixed polynomial eventually divides `ξ_k` and `ψ_k`, the divisions `ξ_k / v` are
eventually exact.)  The predicate is closed under `+`, `-`, `*` and holds for `m_g` (symbol `g`),
`D_g` (symbol `1/g`, `g ≠ 0`) and every finitely supported family (symbol `0`), hence every element
of `Q` has a symbol (`ChiData.exists_hasSymbol_of_mem_Q`).  Uniqueness of symbols is never needed.

## The Germ Lemma

`ChiData.eventually_good`: for `y = (s, m, t) ∈ T` and `n ≥ 2`, all large blocks are good.
Writing `s ~ a/b`, `t ~ c/d`:

* `a ≠ 0`: eventually `im m_k ⊆ im s_kⁿ` (`ChiData.eventually_range_le`), so `im Dₙ ⊆ im sⁿ`;
* `c ≠ 0`: eventually `ker t_kⁿ ⊆ ker m_k` (`ChiData.eventually_ker_le`), so `Dₙ (ker tⁿ) = 0`;
* `a = c = 0`: eventually `s_k m_k = 0 = m_k t_k` (`ChiData.eventually_mul_eq_zero`), so `Dₙ = 0`
  for `n ≥ 2`.
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

open PiRegularDiagonal

variable {K : Type*} [Field K]

/-! ### Exact division along an eventually divisible sequence -/

section Divisible

theorem div_eq_of_eq_mul {p c e : K[X]} (hc : c ≠ 0) (h : p = c * e) : p / c = e := by
  rw [h, mul_div_cancel_left₀ _ hc]

variable {w : ℕ → K[X]}

/-- Cross-multiplication: `u (w/v) = u' (w/v')` eventually, if `u v' = u' v`. -/
theorem eventually_mul_div_eq_of_cross (hw : ∀ g : K[X], g ≠ 0 → ∀ᶠ k in atTop, g ∣ w k)
    {u v u' v' : K[X]} (hv : v ≠ 0) (hv' : v' ≠ 0) (h : u * v' = u' * v) :
    ∀ᶠ k in atTop, u * (w k / v) = u' * (w k / v') := by
  filter_upwards [hw _ (mul_ne_zero hv hv')] with k ⟨γ, hγ⟩
  rw [div_eq_of_eq_mul hv (show w k = v * (v' * γ) by rw [hγ]; ring),
    div_eq_of_eq_mul hv' (show w k = v' * (v * γ) by rw [hγ]; ring)]
  linear_combination γ * h

/-- `⌊u (w/v) / g⌋ = u (w / (g v))` eventually. -/
theorem eventually_mul_div_div (hw : ∀ g : K[X], g ≠ 0 → ∀ᶠ k in atTop, g ∣ w k)
    (u : K[X]) {v g : K[X]} (hv : v ≠ 0) (hg : g ≠ 0) :
    ∀ᶠ k in atTop, u * (w k / v) / g = u * (w k / (g * v)) := by
  filter_upwards [hw _ (mul_ne_zero hg hv)] with k ⟨γ, hγ⟩
  rw [div_eq_of_eq_mul hv (show w k = v * (g * γ) by rw [hγ]; ring),
    div_eq_of_eq_mul (mul_ne_zero hg hv) hγ]
  exact div_eq_of_eq_mul hg (by ring)

/-- Addition of symbols along `w`. -/
theorem eventually_add_eq (hw : ∀ g : K[X], g ≠ 0 → ∀ᶠ k in atTop, g ∣ w k)
    (a₁ a₂ u : K[X]) {b₁ b₂ v : K[X]} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ k in atTop, a₁ * u * (w k / (b₁ * v)) + a₂ * u * (w k / (b₂ * v)) =
      (a₁ * b₂ + a₂ * b₁) * u * (w k / (b₁ * b₂ * v)) := by
  filter_upwards [hw _ (mul_ne_zero (mul_ne_zero hb₁ hb₂) hv)] with k ⟨γ, hγ⟩
  rw [div_eq_of_eq_mul (mul_ne_zero hb₁ hv) (show w k = b₁ * v * (b₂ * γ) by rw [hγ]; ring),
    div_eq_of_eq_mul (mul_ne_zero hb₂ hv) (show w k = b₂ * v * (b₁ * γ) by rw [hγ]; ring),
    div_eq_of_eq_mul (mul_ne_zero (mul_ne_zero hb₁ hb₂) hv) hγ]
  ring

theorem degree_mul_div_le_degree_mul (u p v : K[X]) : (u * (p / v)).degree ≤ (u * p).degree := by
  rw [degree_mul, degree_mul]; exact add_le_add_right (degree_div_le p v) _

end Divisible

namespace ChiData

variable (C : ChiData K)

theorem evDvd_ξ {g : K[X]} (hg : g ≠ 0) : ∀ᶠ k in atTop, g ∣ C.ξ k :=
  (C.eventually_dvd_ξ hg 1).mono fun _ h => by rwa [pow_one] at h

theorem evDvd_ψ {g : K[X]} (hg : g ≠ 0) : ∀ᶠ k in atTop, g ∣ C.ψ k :=
  (C.eventually_dvd_ψ hg 1).mono fun _ h => by rwa [pow_one] at h

theorem μ_neg (k : ℕ) (φ : K[X]) : C.μ k (-φ) = -C.μ k φ := by
  refine LinearMap.ext fun f => ?_; simp [μ_apply]

/-- `x` in block `k`, written with the trivial test pair `(1, 1)`. -/
theorem xFam_apply' (k : ℕ) :
    C.xFam k = rankOne (C.toV k (1 * (C.ξ k / 1))) (C.μ k (1 * (C.ψ k / 1))) := by
  simp [xFam_apply]

/-! ### Symbols -/

/-- **`q` has symbol `a / b`** (see the module docstring): `b ≠ 0`, and for every test pair
`(u, v)`, `v ≠ 0`, eventually (P1) and (P2) hold. -/
def HasSymbol (q : B K) (a b : K[X]) : Prop :=
  b ≠ 0 ∧ ∀ u v : K[X], v ≠ 0 → ∀ᶠ k in atTop,
    q k (C.toV k (u * (C.ξ k / v))) = C.toV k (a * u * (C.ξ k / (b * v))) ∧
    C.μ k (u * (C.ψ k / v)) ∘ₗ q k = C.μ k (a * u * (C.ψ k / (b * v)))

variable {C}

theorem hasSymbol_mFam (g : K[X]) : C.HasSymbol (C.mFam g) g 1 :=
  ⟨one_ne_zero, fun u v _ => Eventually.of_forall fun k =>
    ⟨by rw [mFam_apply, m_toV, one_mul, mul_assoc], by rw [mFam_apply, μ_comp_m, one_mul, mul_assoc]⟩⟩

theorem hasSymbol_DFam {g : K[X]} (hg : g ≠ 0) : C.HasSymbol (DFam g) 1 g := by
  refine ⟨hg, fun u v hv => ?_⟩
  filter_upwards [(C.eventually_degree_mul_ξ_lt u).mono fun k h =>
      (degree_mul_div_le_degree_mul u (C.ξ k) v).trans_lt h,
    (C.eventually_degree_mul_ψ_lt u).mono fun k h =>
      (degree_mul_div_le_degree_mul u (C.ψ k) v).trans_lt h,
    eventually_mul_div_div (fun _ hg => C.evDvd_ξ hg) u hv hg,
    eventually_mul_div_div (fun _ hg => C.evDvd_ψ hg) u hv hg] with k h1 h2 h3 h4
  exact ⟨by rw [DFam_apply, C.D_toV_of_degree_lt _ h1, h3, one_mul],
    by rw [DFam_apply, C.μ_comp_D h2, h4, one_mul]⟩

theorem hasSymbol_of_mem_finSupp {z : B K} (hz : z ∈ finSupp K) : C.HasSymbol z 0 1 :=
  ⟨one_ne_zero, fun u v _ => (mem_finSupp.1 hz).mono fun k hk => by simp [hk]⟩

theorem hasSymbol_zero : C.HasSymbol 0 0 1 := hasSymbol_of_mem_finSupp (zero_mem _)

theorem hasSymbol_one : C.HasSymbol 1 1 1 :=
  ⟨one_ne_zero, fun u v _ => Eventually.of_forall fun k => by
    simp [Module.End.one_eq_id, LinearMap.comp_id]⟩

theorem HasSymbol.neg {q : B K} {a b : K[X]} (h : C.HasSymbol q a b) : C.HasSymbol (-q) (-a) b :=
  ⟨h.1, fun u v hv => (h.2 u v hv).mono fun k ⟨h1, h2⟩ =>
    ⟨by rw [Pi.neg_apply, LinearMap.neg_apply, h1, neg_mul, neg_mul, map_neg],
      by rw [Pi.neg_apply, LinearMap.comp_neg, h2, neg_mul, neg_mul, μ_neg]⟩⟩

theorem HasSymbol.add {q₁ q₂ : B K} {a₁ b₁ a₂ b₂ : K[X]} (h₁ : C.HasSymbol q₁ a₁ b₁)
    (h₂ : C.HasSymbol q₂ a₂ b₂) : C.HasSymbol (q₁ + q₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, fun u v hv => ?_⟩
  filter_upwards [h₁.2 u v hv, h₂.2 u v hv,
    eventually_add_eq (fun _ hg => C.evDvd_ξ hg) a₁ a₂ u h₁.1 h₂.1 hv,
    eventually_add_eq (fun _ hg => C.evDvd_ψ hg) a₁ a₂ u h₁.1 h₂.1 hv] with k e₁ e₂ e₃ e₄
  exact ⟨by rw [Pi.add_apply, LinearMap.add_apply, e₁.1, e₂.1, ← map_add, e₃],
    by rw [Pi.add_apply, LinearMap.comp_add, e₁.2, e₂.2, ← μ_add, e₄]⟩

theorem HasSymbol.mul {q₁ q₂ : B K} {a₁ b₁ a₂ b₂ : K[X]} (h₁ : C.HasSymbol q₁ a₁ b₁)
    (h₂ : C.HasSymbol q₂ a₂ b₂) : C.HasSymbol (q₁ * q₂) (a₁ * a₂) (b₁ * b₂) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, fun u v hv => ?_⟩
  filter_upwards [h₂.2 u v hv, h₁.2 (a₂ * u) (b₂ * v) (mul_ne_zero h₂.1 hv), h₁.2 u v hv,
    h₂.2 (a₁ * u) (b₁ * v) (mul_ne_zero h₁.1 hv)] with k e₂ e₁ f₁ f₂
  refine ⟨?_, ?_⟩
  · rw [Pi.mul_apply, mul_apply_eq_comp, e₂.1, e₁.1]
    simp only [mul_assoc]
  · rw [Pi.mul_apply, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, f₁.2, f₂.2,
      show a₂ * (a₁ * u) = a₁ * a₂ * u by ring, show b₂ * (b₁ * v) = b₁ * b₂ * v by ring]

theorem HasSymbol.pow {q : B K} {a b : K[X]} (h : C.HasSymbol q a b) (n : ℕ) :
    C.HasSymbol (q ^ n) (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using hasSymbol_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

variable (C)

/-- Every element of `𝒜` has a symbol. -/
theorem exists_hasSymbol_of_mem_A {q : B K} (hq : q ∈ C.A) : ∃ a b, C.HasSymbol q a b := by
  refine C.A_induction (p := fun q => ∃ a b, C.HasSymbol q a b) (fun g => ⟨_, _, hasSymbol_mFam g⟩)
    (fun g => ?_) ⟨_, _, hasSymbol_zero⟩ ⟨_, _, hasSymbol_one⟩
    (fun _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => ⟨_, _, h₁.add h₂⟩) (fun _ ⟨_, _, h⟩ => ⟨_, _, h.neg⟩)
    (fun _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => ⟨_, _, h₁.mul h₂⟩) hq
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨_, _, by rw [DFam_zero]; exact hasSymbol_zero⟩
  · exact ⟨_, _, hasSymbol_DFam hg⟩

/-- **Every element of `Q` has a symbol** (P1/P2 of decisive NOTES §2). -/
theorem exists_hasSymbol_of_mem_Q {q : B K} (hq : q ∈ C.Q) : ∃ a b, C.HasSymbol q a b := by
  obtain ⟨a, ha, z, hz, rfl⟩ := C.mem_Q_iff_exists_add.1 hq
  obtain ⟨_, _, h⟩ := C.exists_hasSymbol_of_mem_A ha
  exact ⟨_, _, h.add (hasSymbol_of_mem_finSupp hz)⟩

/-! ### The three cases of the Germ Lemma -/

/-- If `s` has a nonzero symbol, then eventually `im m_k ⊆ im s_kⁿ` for every `m ∈ M`. -/
theorem eventually_range_le {s : B K} {a b : K[X]} (hs : C.HasSymbol s a b) (ha : a ≠ 0)
    (n : ℕ) {m : B K} (hm : m ∈ C.M) : ∀ᶠ k in atTop, ∀ z, ∃ w, m k z = (s k ^ n) w := by
  refine C.M_induction_eventually (Φ := fun k f => ∀ z, ∃ w, f z = (s k ^ n) w)
    (fun k z => ⟨0, by simp⟩) ?_ ?_ ?_ hm
  · intro k f g hf hg z
    obtain ⟨w₁, h₁⟩ := hf z
    obtain ⟨w₂, h₂⟩ := hg z
    exact ⟨w₁ + w₂, by rw [LinearMap.add_apply, h₁, h₂, map_add]⟩
  · intro k f hf z
    obtain ⟨w, h⟩ := hf z
    exact ⟨-w, by rw [LinearMap.neg_apply, h, map_neg]⟩
  · intro q hq q' _
    obtain ⟨α, β, hqs⟩ := C.exists_hasSymbol_of_mem_Q hq
    have hsn := hs.pow n
    have hab : a ^ n * β ≠ 0 := mul_ne_zero (pow_ne_zero n ha) hqs.1
    filter_upwards [hqs.2 1 1 one_ne_zero, hsn.2 (b ^ n * α) (a ^ n * β) hab,
      eventually_mul_div_eq_of_cross (fun _ hg => C.evDvd_ξ hg)
        (mul_ne_zero (pow_ne_zero n hs.1) hab) (mul_ne_zero hqs.1 one_ne_zero)
        (show a ^ n * (b ^ n * α) * (β * 1) = α * 1 * (b ^ n * (a ^ n * β)) by ring)]
      with k e₁ e₂ e₃
    intro z
    refine ⟨C.μ k (1 * (C.ψ k / 1)) (q' k z) • C.toV k (b ^ n * α * (C.ξ k / (a ^ n * β))), ?_⟩
    rw [map_smul, ← Pi.pow_apply, e₂.1, e₃, ← e₁.1, xFam_apply']
    simp [mul_apply_eq_comp]

/-- If `t` has a nonzero symbol, then eventually `ker t_kⁿ ⊆ ker m_k` for every `m ∈ M`. -/
theorem eventually_ker_le {t : B K} {c d : K[X]} (ht : C.HasSymbol t c d) (hc : c ≠ 0)
    (n : ℕ) {m : B K} (hm : m ∈ C.M) :
    ∀ᶠ k in atTop, ∀ z, (t k ^ n) z = 0 → m k z = 0 := by
  refine C.M_induction_eventually (Φ := fun k f => ∀ z, (t k ^ n) z = 0 → f z = 0)
    (fun k z _ => rfl) ?_ ?_ ?_ hm
  · intro k f g hf hg z hz
    rw [LinearMap.add_apply, hf z hz, hg z hz, add_zero]
  · intro k f hf z hz
    rw [LinearMap.neg_apply, hf z hz, neg_zero]
  · intro q _ q' hq'
    obtain ⟨α, β, hqs⟩ := C.exists_hasSymbol_of_mem_Q hq'
    have htn := ht.pow n
    have hcb : c ^ n * β ≠ 0 := mul_ne_zero (pow_ne_zero n hc) hqs.1
    filter_upwards [hqs.2 1 1 one_ne_zero, htn.2 (d ^ n * α) (c ^ n * β) hcb,
      eventually_mul_div_eq_of_cross (fun _ hg => C.evDvd_ψ hg)
        (mul_ne_zero (pow_ne_zero n ht.1) hcb) (mul_ne_zero hqs.1 one_ne_zero)
        (show c ^ n * (d ^ n * α) * (β * 1) = α * 1 * (d ^ n * (c ^ n * β)) by ring)]
      with k e₁ e₂ e₃
    intro z hz
    have h0 : C.μ k (1 * (C.ψ k / 1)) (q' k z) = 0 := by
      rw [← LinearMap.comp_apply, e₁.2, ← e₃, ← e₂.2, LinearMap.comp_apply, Pi.pow_apply, hz,
        map_zero]
    simp only [xFam_apply', mul_apply_eq_comp, rankOne_apply, h0, zero_smul, map_zero]

/-- If `s` and `t` both have symbol `0`, then eventually `s_k m_k = 0 = m_k t_k`. -/
theorem eventually_mul_eq_zero {s t : B K} {b d : K[X]} (hs : C.HasSymbol s 0 b)
    (ht : C.HasSymbol t 0 d) {m : B K} (hm : m ∈ C.M) :
    ∀ᶠ k in atTop, s k * m k = 0 ∧ m k * t k = 0 := by
  refine C.M_induction_eventually (Φ := fun k f => s k * f = 0 ∧ f * t k = 0)
    (fun k => by simp) ?_ ?_ ?_ hm
  · intro k f g hf hg
    simp [mul_add, add_mul, hf.1, hf.2, hg.1, hg.2]
  · intro k f hf
    exact ⟨(mul_neg (s k) f).trans (by rw [hf.1, neg_zero]),
      (neg_mul f (t k)).trans (by rw [hf.2, neg_zero])⟩
  · intro q hq q' hq'
    obtain ⟨α, β, hqs⟩ := C.exists_hasSymbol_of_mem_Q hq
    obtain ⟨α', β', hqs'⟩ := C.exists_hasSymbol_of_mem_Q hq'
    filter_upwards [(hs.mul hqs).2 1 1 one_ne_zero, (hqs'.mul ht).2 1 1 one_ne_zero]
      with k e₁ e₂
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, ← Pi.mul_apply s q k, xFam_apply', mul_rankOne, e₁.1]
      simp
    · rw [mul_assoc, ← Pi.mul_apply q' t k, xFam_apply', mul_assoc, rankOne_mul, e₂.2]
      simp

/-- **The Germ Lemma.** For `y ∈ T` and `n ≥ 2`, all sufficiently large blocks are good. -/
theorem eventually_good {y : ∀ k, R2 K k} (hy : y ∈ C.T) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ k in atTop, good y n k := by
  obtain ⟨s, hs, m, hm, t, ht, rfl⟩ := C.mem_T_iff.1 hy
  obtain ⟨a, b, hsa⟩ := C.exists_hasSymbol_of_mem_Q hs
  obtain ⟨c, d, htc⟩ := C.exists_hasSymbol_of_mem_Q ht
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · subst ha hc
      filter_upwards [C.eventually_mul_eq_zero hsa htc hm] with k ⟨h₁, h₂⟩
      rw [good_tri]
      intro v _
      refine ⟨0, ?_⟩
      rw [map_zero, Tri.offDiag, Finset.sum_eq_zero, LinearMap.zero_apply]
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · obtain ⟨j, hj⟩ : ∃ j, n - 1 - 0 = j + 1 := ⟨n - 2, by omega⟩
        rw [hj, pow_zero, one_mul, pow_succ', ← mul_assoc, h₂, zero_mul]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [pow_succ, mul_assoc (s k ^ j) (s k) (m k), h₁, mul_zero, zero_mul]
    · filter_upwards [C.eventually_ker_le htc hc n hm] with k hk
      rw [good_tri]
      intro v hv
      refine ⟨0, ?_⟩
      rw [map_zero, Tri.offDiag, LinearMap.sum_apply, Finset.sum_eq_zero]
      intro i _
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hk _ ?_, map_zero]
      rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hv,
        map_zero]
  · filter_upwards [C.eventually_range_le hsa ha n hm] with k hk
    rw [good_tri]
    intro v _
    have hmem : Tri.offDiag (s k) (m k) (t k) n v ∈ LinearMap.range (s k ^ n) := by
      rw [Tri.offDiag, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨w, hw⟩ := hk ((t k ^ (n - 1 - i)) v)
      refine ⟨(s k ^ i) w, ?_⟩
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hw, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
    exact hmem

end ChiData

end BiToeplitz

end DartLean
