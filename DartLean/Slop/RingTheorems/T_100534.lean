module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100534` — a uniform ring is McCoy (same side)

**Proof** (left-handed, as `P_105`/`P_156` are stated).  Let `R` be left uniform, `f g = 0` with
`f ≠ 0`.  We show every coefficient `b_j` of `g` is a right zero-divisor (`l.ann(b_j) ≠ 0`);
uniformity then makes the finite intersection `⋂ l.ann(b_j)` nonzero, and any `r ≠ 0` in it
has `C r * g = 0`.

Let `ι : R → E` be an injective hull of `ₗR` (`exists_isInjectiveHull`); since `R` is uniform,
any two nonzero submodules of `E` meet.  Extend `x ↦ x b_t` to `β_t ∈ End_R(E)`; `β_t` is
injective iff `l.ann(b_t) = 0` (`R` is essential in `E`).  If some `l.ann(b_t) = 0`, take the
largest such `k`.  The coefficients of `x^{k+l}` in `f g = 0`, `l = 0, …, deg f`, say
`Σ_i β_{k+l-i}(a_i) = 0`: a square system over `End_R(E)` whose diagonal entries `β_k` are
injective and whose below-diagonal entries `β_{k+l-i}` (`k + l - i > k`) are not.  Such a system
has only the trivial solution in `E` (`Uniform.eq_zero_of_triangular`, Gaussian elimination of
the last unknown, using injectivity of `E` to factor `C_{l,n}` through the injective `C_{n,n}`
and uniformity of `E` to keep the diagonal injective and the lower part non-injective).  So
every `a_i = 0`, contradicting `f ≠ 0`.

This is the Toeplitz argument over the local ring `End(E)` (Anderson–Fuller, *Rings and
Categories of Modules*, 2nd ed., GTM 13, Lemma 25.4 for locality), with the matrix inversion
replaced by back-substitution. -/

namespace Uniform

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- In a module where nonzero submodules meet, an injective map minus a non-injective one
(post-composed with anything) is injective. -/
theorem injective_sub_comp
    (hU : ∀ K₁ K₂ : Submodule R E, K₁ ≠ ⊥ → K₂ ≠ ⊥ → K₁ ⊓ K₂ ≠ ⊥)
    {d e : E →ₗ[R] E} (w : E →ₗ[R] E) (hd : Function.Injective d)
    (he : ¬ Function.Injective e) : Function.Injective (d - w ∘ₗ e) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have he' : LinearMap.ker e ≠ ⊥ := fun h => he (LinearMap.ker_eq_bot.mp h)
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hU _ _ hne he')
  apply hx0
  have hx2' : e x = 0 := hx2
  have hx1' : d x - w (e x) = 0 := hx1
  rw [hx2', map_zero, sub_zero] at hx1'
  exact hd (by rw [hx1', map_zero])

/-- Non-injective maps are closed under subtraction when nonzero submodules meet. -/
theorem not_injective_sub
    (hU : ∀ K₁ K₂ : Submodule R E, K₁ ≠ ⊥ → K₂ ≠ ⊥ → K₁ ⊓ K₂ ≠ ⊥)
    {a b : E →ₗ[R] E} (ha : ¬ Function.Injective a) (hb : ¬ Function.Injective b) :
    ¬ Function.Injective (a - b) := by
  have ha' : LinearMap.ker a ≠ ⊥ := fun h => ha (LinearMap.ker_eq_bot.mp h)
  have hb' : LinearMap.ker b ≠ ⊥ := fun h => hb (LinearMap.ker_eq_bot.mp h)
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hU _ _ ha' hb')
  intro hinj
  apply hx0
  apply hinj
  have h1 : a x = 0 := hx1
  have h2 : b x = 0 := hx2
  simp [h1, h2]

theorem not_injective_comp {a : E →ₗ[R] E} (w : E →ₗ[R] E) (ha : ¬ Function.Injective a) :
    ¬ Function.Injective (w ∘ₗ a) := fun h => ha (Function.Injective.of_comp h)

/-- **Triangular elimination.**  Over an injective module `E` in which nonzero submodules meet,
a square linear system `Σ_{i<n} C l i (v i) = 0` (`l < n`) whose diagonal entries are injective
and whose strictly-lower entries are non-injective has only the trivial solution. -/
theorem eq_zero_of_triangular (hE : Module.Injective R E)
    (hU : ∀ K₁ K₂ : Submodule R E, K₁ ≠ ⊥ → K₂ ≠ ⊥ → K₁ ⊓ K₂ ≠ ⊥) :
    ∀ (n : ℕ) (C : ℕ → ℕ → E →ₗ[R] E) (v : ℕ → E),
      (∀ l < n, Function.Injective (C l l)) →
      (∀ l < n, ∀ i < l, ¬ Function.Injective (C l i)) →
      (∀ l < n, ∑ i ∈ Finset.range n, C l i (v i) = 0) → ∀ i < n, v i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro C v hdiag hlow hsys
    -- factor `C l n` through the injective `C n n`
    have hw : ∀ l, ∃ w : E →ₗ[R] E, ∀ x, w (C n n x) = C l n x := fun l =>
      hE.out (C n n) (hdiag n (Nat.lt_succ_self n)) (C l n)
    choose w hw using hw
    set C' : ℕ → ℕ → E →ₗ[R] E := fun l i => C l i - w l ∘ₗ C n i with hC'
    have hrows : ∀ l < n, ∑ i ∈ Finset.range n, C' l i (v i) = 0 := by
      intro l hl
      have h1 := hsys l (by omega)
      have h2 := hsys n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ] at h1 h2
      have h3 : ∑ i ∈ Finset.range n, C' l i (v i) =
          (∑ i ∈ Finset.range n, C l i (v i)) - w l (∑ i ∈ Finset.range n, C n i (v i)) := by
        simp [hC', Finset.sum_sub_distrib, map_sum]
      rw [h3, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, map_neg, hw]
      abel
    have hlow' : ∀ i < n, v i = 0 := by
      refine ih C' v (fun l hl => ?_) (fun l hl i hi => ?_) hrows
      · exact injective_sub_comp hU (w l) (hdiag l (by omega)) (hlow n (Nat.lt_succ_self n) l hl)
      · exact not_injective_sub hU (hlow l (by omega) i hi)
          (not_injective_comp _ (hlow n (Nat.lt_succ_self n) i (by omega)))
    have hn : C n n (v n) = 0 := by
      have h2 := hsys n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
        rw [hlow' i (Finset.mem_range.mp hi), map_zero]), zero_add] at h2
      exact h2
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hlow' i hi
    · exact hdiag i hi (by rw [hn, map_zero])

end Uniform

variable {R : Type u} [Ring R]

/-- In a left uniform ring, every coefficient of a nonzero right factor `g` of `f g = 0`
(`f ≠ 0`) is a right zero-divisor. -/
theorem uniform_coeff_rightZeroDivisor (hR : P_105.left R) {f g : Polynomial R} (hf : f ≠ 0)
    (hfg : f * g = 0) (j : ℕ) : ∃ x : R, x ≠ 0 ∧ x * g.coeff j = 0 := by
  obtain ⟨hnt, hU0⟩ := hR
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  -- nonzero submodules of `E` meet
  have hpull : ∀ K : Submodule R E, K ≠ ⊥ → K.comap ι ≠ ⊥ := by
    intro K hK
    obtain ⟨y, ⟨⟨x, rfl⟩, hyK⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range K hK)
    exact (Submodule.ne_bot_iff _).mpr ⟨x, hyK, fun h => hy0 (by rw [h, map_zero])⟩
  have hU : ∀ K₁ K₂ : Submodule R E, K₁ ≠ ⊥ → K₂ ≠ ⊥ → K₁ ⊓ K₂ ≠ ⊥ := by
    intro K₁ K₂ h₁ h₂
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hU0 _ _ (hpull K₁ h₁) (hpull K₂ h₂))
    exact (Submodule.ne_bot_iff _).mpr
      ⟨ι x, ⟨hx1, hx2⟩, fun h => hx0 (hι.injective_map (by rw [h, map_zero]))⟩
  -- extensions of right multiplications
  have hβ : ∀ t : ℕ, ∃ β : E →ₗ[R] E, ∀ x : R, β (ι x) = ι (x * g.coeff t) := fun t =>
    hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.toSpanSingleton R R (g.coeff t))
  choose β hβ using hβ
  have hinj_iff : ∀ t, Function.Injective (β t) ↔ ∀ x : R, x * g.coeff t = 0 → x = 0 := by
    intro t
    constructor
    · intro h x hx
      exact hι.injective_map (h (by rw [hβ, hx, map_zero, map_zero]))
    · intro h
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      obtain ⟨_, ⟨⟨x, rfl⟩, hxK⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
      have hx : ι (x * g.coeff t) = 0 := by rw [← hβ]; exact hxK
      have : x = 0 := h x (hι.injective_map (by rw [hx, map_zero]))
      exact hx0 (by rw [this, map_zero])
  by_contra hj
  push Not at hj
  -- the largest index `k` with `l.ann (b_k) = 0`
  have hex : ∃ t, ∀ x : R, x * g.coeff t = 0 → x = 0 :=
    ⟨j, fun x hx => by_contra fun h => hj x h |>.elim (by rw [hx])⟩
  have hbdd : ∀ t, (∀ x : R, x * g.coeff t = 0 → x = 0) → t ≤ g.natDegree := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have := ht 1 (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero])
    exact one_ne_zero this
  classical
  let k := Nat.findGreatest (fun t => ∀ x : R, x * g.coeff t = 0 → x = 0) g.natDegree
  have hk : ∀ x : R, x * g.coeff k = 0 → x = 0 := by
    obtain ⟨t, ht⟩ := hex
    exact Nat.findGreatest_spec (P := fun t => ∀ x : R, x * g.coeff t = 0 → x = 0) (hbdd t ht) ht
  have hk_max : ∀ t, k < t → ¬ ∀ x : R, x * g.coeff t = 0 → x = 0 := by
    intro t hkt ht
    exact Nat.findGreatest_is_greatest (P := fun t => ∀ x : R, x * g.coeff t = 0 → x = 0) hkt
      (hbdd t ht) ht
  set n := f.natDegree + 1 with hn
  let C : ℕ → ℕ → E →ₗ[R] E := fun l i => if i ≤ k + l then β (k + l - i) else 0
  have hdiag : ∀ l < n, Function.Injective (C l l) := by
    intro l _
    simp only [C, show l ≤ k + l by omega, ite_true, show k + l - l = k by omega]
    exact (hinj_iff k).mpr hk
  have hlow : ∀ l < n, ∀ i < l, ¬ Function.Injective (C l i) := by
    intro l _ i hi
    simp only [C, show i ≤ k + l by omega, ite_true]
    rw [hinj_iff]
    exact hk_max _ (by omega)
  have hsys : ∀ l < n, ∑ i ∈ Finset.range n, C l i (ι (f.coeff i)) = 0 := by
    intro l _
    have hcoeff : (f * g).coeff (k + l) = 0 := by rw [hfg, Polynomial.coeff_zero]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    set F : ℕ → R := fun i => if i ≤ k + l then f.coeff i * g.coeff (k + l - i) else 0 with hF
    have hterm : ∀ i, C l i (ι (f.coeff i)) = ι (F i) := by
      intro i
      simp only [C, hF]
      split_ifs <;> simp [hβ]
    have hM1 : ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range (max n (k + l + 1)), F i := by
      apply Finset.sum_subset
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [hF, Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega)]
    have hM2 : ∑ i ∈ Finset.range (k + l + 1), F i =
        ∑ i ∈ Finset.range (max n (k + l + 1)), F i := by
      apply Finset.sum_subset
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [hF, show ¬ i ≤ k + l by omega]
    have hM3 : ∑ i ∈ Finset.range (k + l + 1), F i = 0 := by
      rw [← hcoeff]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp [hF, show i ≤ k + l by omega]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum, hM1, ← hM2, hM3, map_zero]
  have hv := Uniform.eq_zero_of_triangular hι.injective_module hU n C (fun i => ι (f.coeff i))
    hdiag hlow hsys
  apply hf
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i < n
  · exact hι.injective_map (by rw [hv i hi, map_zero])
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Left form**: a left uniform ring is left McCoy (`P_156`'s `C r * g = 0` form). -/
theorem T_100534_left (hR : P_105.left R) : P_156.left R := by
  intro f g hf _ hfg
  have hnt : Nontrivial R := hR.1
  let L : ℕ → Ideal R := fun j => LinearMap.ker (LinearMap.toSpanSingleton R R (g.coeff j))
  have hL : ∀ j, L j ≠ ⊥ := by
    intro j
    obtain ⟨x, hx0, hx⟩ := uniform_coeff_rightZeroDivisor hR hf hfg j
    exact (Submodule.ne_bot_iff _).mpr ⟨x, by simpa [L] using hx, hx0⟩
  have hinf : ∀ s : Finset ℕ, (⨅ j ∈ s, L j) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.iInf_insert]
      exact hR.2 _ _ (hL a) ih
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp (hinf (Finset.range (g.natDegree + 1)))
  refine ⟨r, hr0, ?_⟩
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  by_cases hj : j ≤ g.natDegree
  · have := (Submodule.mem_iInf _).mp hr j
    have := (Submodule.mem_iInf _).mp this (Finset.mem_range.mpr (by omega))
    simpa [L] using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- **`T_100534`** (DaRT row `3:105 ⟹ 3:156`): a right uniform ring is right McCoy. -/
@[dart_ring_theorem]
theorem T_100534 (hR : P_105.right R) : P_156.right R :=
  T_100534_left (R := Rᵐᵒᵖ) hR

end DartLean
