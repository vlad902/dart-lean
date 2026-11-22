module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100865` — an Abelian left CS ring is left McCoy

It generalizes `T_100534` (uniform ⟹ McCoy, same side): a uniform ring is CS with trivial
idempotents.

**Proof.**  No published source is known; the proof is this project's own.  Let
`f g = 0` with `f, g ≠ 0`, `g = Σ b_t xᵗ`; we find `z ≠ 0` with `z b_t = 0` for all `t`.
1. *Central supports.*  By left CS, `l(b_t)` is essential in a summand `R e_t`; `e_t` is a central
   idempotent (Abelian) (`exists_idem_support`).
2. *An atom.*  Refining along `e_t` / `1 - e_t` one `t` at a time gives a central idempotent `ε`
   with `f ε ≠ 0` and, for each `t ≤ deg g`, `ε e_t = ε` or `ε e_t = 0` (`exists_atom`).  On
   `N = R ε`: if `ε e_t = ε`, `l(b_t) ∩ N` is essential in `N` ("`Ess t`"); if `ε e_t = 0`, it is
   `0` ("`P t`").
3. *All `Ess`.*  A finite intersection of essential left ideals of `N ≠ 0` is nonzero: done.
4. *Some `P`.*  Take the largest such `k`.  Let `E` be an injective hull of `N` and `β_t` an
   extension of `y ↦ y b_t` on `N` (`ε` is central).  `β_k` is injective, `β_t` for `t > k` has
   essential kernel, and the coefficients of `x^{k+l}` in `(f ε) g = 0` give a square triangular
   system for the `a_i ε` (`a_i` the coefficients of `f`).  `eq_zero_of_triangular` (the
   elimination of `T_100534`, with "non-injective in a uniform module" replaced by "essential
   kernel") forces `f ε = 0`: a contradiction. -/

namespace AbelianCSMcCoy

section Elim

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- `a` has essential kernel, elementwise. -/
def EssKer (a : E →ₗ[R] E) : Prop := ∀ x : E, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ a (r • x) = 0

theorem injective_sub_comp {d e : E →ₗ[R] E} (w : E →ₗ[R] E) (hd : Function.Injective d)
    (he : EssKer e) : Function.Injective (d - w ∘ₗ e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨r, hr0, hr⟩ := he x hx0
  apply hr0
  apply hd
  have h1 : (d - w ∘ₗ e) (r • x) = 0 := by rw [map_smul, hx, smul_zero]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hr, map_zero, sub_zero] at h1
  rw [h1, map_zero]

theorem essKer_sub {a b : E →ₗ[R] E} (ha : EssKer a) (hb : EssKer b) : EssKer (a - b) := by
  intro x hx
  obtain ⟨r, hr0, hr⟩ := ha x hx
  obtain ⟨s, hs0, hs⟩ := hb _ hr0
  refine ⟨s * r, by rwa [mul_smul], ?_⟩
  rw [mul_smul, LinearMap.sub_apply, hs, map_smul, hr, smul_zero, sub_zero]

theorem essKer_comp {a : E →ₗ[R] E} (w : E →ₗ[R] E) (ha : EssKer a) : EssKer (w ∘ₗ a) := by
  intro x hx
  obtain ⟨r, hr0, hr⟩ := ha x hx
  exact ⟨r, hr0, by rw [LinearMap.comp_apply, hr, map_zero]⟩

/-- **Triangular elimination.**  Over an injective module `E`, a square linear system
`Σ_{i<n} C l i (v i) = 0` (`l < n`) whose diagonal entries are injective and whose strictly-lower
entries have essential kernel has only the trivial solution. -/
theorem eq_zero_of_triangular (hE : Module.Injective R E) :
    ∀ (n : ℕ) (C : ℕ → ℕ → E →ₗ[R] E) (v : ℕ → E),
      (∀ l < n, Function.Injective (C l l)) →
      (∀ l < n, ∀ i < l, EssKer (C l i)) →
      (∀ l < n, ∑ i ∈ Finset.range n, C l i (v i) = 0) → ∀ i < n, v i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro C v hdiag hlow hsys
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
      · exact injective_sub_comp (w l) (hdiag l (by omega)) (hlow n (Nat.lt_succ_self n) l hl)
      · exact essKer_sub (hlow l (by omega) i hi)
          (essKer_comp _ (hlow n (Nat.lt_succ_self n) i (by omega)))
    have hn : C n n (v n) = 0 := by
      have h2 := hsys n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
        rw [hlow' i (Finset.mem_range.mp hi), map_zero]), zero_add] at h2
      exact h2
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hlow' i hi
    · exact hdiag i hi (by rw [hn, map_zero])

end Elim

variable {R : Type u} [Ring R]

/-- **Supports in a left CS ring.**  Every left ideal `I` lies in `R e` (`e` idempotent) and meets
every nonzero cyclic left ideal inside `R e`. -/
theorem exists_idem_support (h110 : P_110.left R) (I : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ y ∈ I, y * e = y) ∧
      ∀ y : R, y * e = y → y ≠ 0 → ∃ s : R, s * y ≠ 0 ∧ s * y ∈ I := by
  by_cases hI : I = ⊥
  · refine ⟨0, IsIdempotentElem.zero, fun y hy => ?_, fun y hy hy0 => absurd ?_ hy0⟩
    · rw [hI, Submodule.mem_bot] at hy; simp [hy]
    · rw [← hy, mul_zero]
  obtain ⟨D, ⟨D', hc⟩, hess⟩ := h110 I hI
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  have memD : ∀ y : R, y ∈ D ↔ y * e = y := by
    intro y
    refine ⟨fun hy => ?_, fun hy => hy ▸ D.smul_mem y he⟩
    have h1 : y * e' = y - y * e := by
      rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hee, mul_one]
    have h2 : y * e' ∈ D ⊓ D' := ⟨h1 ▸ D.sub_mem hy (D.smul_mem y he), D'.smul_mem y he'⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot, h1, sub_eq_zero] at h2
    exact h2.symm
  refine ⟨e, (memD e).mp he, fun y hy => (memD y).mp (hess.le hy), fun y hy hy0 => ?_⟩
  have hle : Ideal.span ({y} : Set R) ≤ D :=
    (Ideal.span_singleton_le_iff_mem _).mpr ((memD y).mpr hy)
  have hne : Ideal.span ({y} : Set R) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨z, ⟨hzI, hzy⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess.2 _ hle hne)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
  exact ⟨s, hz0, hzI⟩

/-- **An atom of the Boolean algebra of central idempotents** that does not kill `a`. -/
theorem exists_atom (e : ℕ → R) (he : ∀ t, IsIdempotentElem (e t))
    (hc : ∀ t x, e t * x = x * e t) (a : ℕ → R) (ha : ∃ i, a i ≠ 0) (s : Finset ℕ) :
    ∃ ε : R, IsIdempotentElem ε ∧ (∀ x, ε * x = x * ε) ∧ (∃ i, a i * ε ≠ 0) ∧
      ∀ t ∈ s, ε * e t = ε ∨ ε * e t = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := ha
    exact ⟨1, IsIdempotentElem.one, fun x => by simp, ⟨i, by simpa using hi⟩, by simp⟩
  | insert t s _ ih =>
    obtain ⟨ε, hε, hεc, ⟨i, hi⟩, hd⟩ := ih
    have hcomm : Commute ε (e t) := hεc (e t)
    by_cases h : ∃ j, a j * (ε * e t) ≠ 0
    · refine ⟨ε * e t, hε.mul_of_commute hcomm (he t), fun x => ?_, h, ?_⟩
      · rw [mul_assoc, hc t x, ← mul_assoc, hεc x, mul_assoc]
      · intro t' ht'
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · left; rw [mul_assoc, (he t').eq]
        · have : ε * e t * e t' = ε * e t' * e t := by
            rw [mul_assoc, hc t (e t'), ← mul_assoc]
          rcases hd t' ht' with h' | h' <;> rw [this, h'] <;> simp
    · push Not at h
      have hcomm' : Commute ε (1 - e t) := (Commute.one_right ε).sub_right hcomm
      refine ⟨ε * (1 - e t), hε.mul_of_commute hcomm' (he t).one_sub, fun x => ?_,
        ⟨i, ?_⟩, ?_⟩
      · exact (Commute.mul_left (hεc x) ((Commute.one_left x).sub_left (hc t x))).eq
      · rwa [mul_sub, mul_one, mul_sub, h i, sub_zero]
      · intro t' ht'
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · right; rw [mul_assoc, sub_mul, one_mul, (he t').eq, sub_self, mul_zero]
        · have : ε * (1 - e t) * e t' = ε * e t' * (1 - e t) := by
            rw [mul_assoc, sub_mul, one_mul, hc t (e t')]
            simp only [mul_sub, mul_one, mul_assoc]
          rcases hd t' ht' with h' | h' <;> rw [this, h'] <;> simp

/-- **Left form**: an Abelian left CS ring is left McCoy. -/
theorem T_100865_left (h40 : P_40 R) (h110 : P_110.left R) : P_156.left R := by
  classical
  intro f g hf hg hfg
  set m := g.natDegree with hm
  let I : ℕ → Ideal R := fun t => LinearMap.ker (LinearMap.toSpanSingleton R R (g.coeff t))
  have memI : ∀ t y, y ∈ I t ↔ y * g.coeff t = 0 := fun t y => by simp [I]
  choose e he hIe hess using fun t => exists_idem_support h110 (I t)
  have hc : ∀ t x, e t * x = x * e t := fun t x => h40 (e t) (he t) x
  have hf0 : ∃ i, f.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i => by simp [h i])
  obtain ⟨ε, hε, hεc, ⟨i₀, hi₀⟩, hdich⟩ :=
    exists_atom e he hc f.coeff hf0 (Finset.range (m + 1))
  have hε0 : ε ≠ 0 := fun h => hi₀ (by rw [h, mul_zero])
  -- the two kinds of coefficients on `N = R ε`
  let P : ℕ → Prop := fun t => ∀ y : R, y * ε = y → y * g.coeff t = 0 → y = 0
  let Ess : ℕ → Prop := fun t =>
    ∀ y : R, y * ε = y → y ≠ 0 → ∃ s : R, s * y ≠ 0 ∧ s * y * g.coeff t = 0
  have hhigh : ∀ t, m < t → Ess t := by
    intro t ht y _ hy0
    exact ⟨1, by rwa [one_mul], by rw [Polynomial.coeff_eq_zero_of_natDegree_lt ht, mul_zero]⟩
  have hdi : ∀ t, P t ∨ Ess t := by
    intro t
    by_cases ht : t ≤ m
    · rcases hdich t (Finset.mem_range.mpr (by omega)) with h | h
      · right
        intro y hy hy0
        have hye : y * e t = y := by rw [← hy, mul_assoc, h]
        obtain ⟨s, hs0, hsI⟩ := hess t y hye hy0
        exact ⟨s, hs0, (memI t _).mp hsI⟩
      · left
        intro y hy hyb
        have := hIe t y ((memI t y).mpr hyb)
        rw [← this, ← hy, mul_assoc, h, mul_zero]
    · exact Or.inr (hhigh t (by omega))
  by_cases hA : ∀ t ≤ m, Ess t
  · -- all coefficients are of essential type: intersect
    have key : ∀ s : Finset ℕ, (∀ t ∈ s, Ess t) →
        ∃ z : R, z * ε = z ∧ z ≠ 0 ∧ ∀ t ∈ s, z * g.coeff t = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨ε, hε.eq, hε0, by simp⟩
      | insert t s _ ih =>
        intro hs
        obtain ⟨z, hz, hz0, hzs⟩ := ih fun t' ht' => hs t' (Finset.mem_insert_of_mem ht')
        obtain ⟨c, hc0, hcz⟩ := hs t (Finset.mem_insert_self t s) z hz hz0
        refine ⟨c * z, by rw [mul_assoc, hz], hc0, fun t' ht' => ?_⟩
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · exact hcz
        · rw [mul_assoc, hzs t' ht', mul_zero]
    obtain ⟨z, -, hz0, hzs⟩ := key (Finset.range (m + 1))
      fun t ht => hA t (by simpa [Nat.lt_succ_iff] using ht)
    refine ⟨z, hz0, AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_⟩
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    by_cases hj : j ≤ m
    · exact hzs j (Finset.mem_range.mpr (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  -- some coefficient is of injective type: take the largest one
  push Not at hA
  obtain ⟨t₀, ht₀m, ht₀⟩ := hA
  have hPt₀ : P t₀ := (hdi t₀).resolve_right ht₀
  let k := Nat.findGreatest P m
  have hk : P k := Nat.findGreatest_spec (P := P) ht₀m hPt₀
  have hk_max : ∀ t, k < t → Ess t := by
    intro t hkt
    by_cases htm : t ≤ m
    · exact (hdi t).resolve_left (Nat.findGreatest_is_greatest (P := P) hkt htm)
    · exact hhigh t (by omega)
  -- the left ideal `N = R ε` and its injective hull
  let N : Submodule R R := LinearMap.ker (LinearMap.mulRight R ε - LinearMap.id)
  have memN : ∀ y : R, y ∈ N ↔ y * ε = y := fun y => by simp [N, sub_eq_zero]
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) N
  let π : R →ₗ[R] N := LinearMap.codRestrict N (LinearMap.mulRight R ε)
    (fun y => (memN _).mpr (by simp [mul_assoc, hε.eq]))
  have hπ : ∀ y, (π y : R) = y * ε := fun y => rfl
  have hbN : ∀ t, ∀ y ∈ N, y * g.coeff t ∈ N := fun t y hy => by
    rw [memN] at hy ⊢
    rw [mul_assoc, ← hεc, ← mul_assoc, hy]
  let ρ : ℕ → N →ₗ[R] N := fun t => (LinearMap.mulRight R (g.coeff t)).restrict (hbN t)
  have hρ : ∀ t y, (ρ t y : R) = (y : R) * g.coeff t := fun t y => rfl
  have hβ : ∀ t : ℕ, ∃ β : E →ₗ[R] E, ∀ x : N, β (ι x) = ι (ρ t x) := fun t =>
    hι.injective_module.out ι hι.injective_map (ι ∘ₗ ρ t)
  choose β hβ using hβ
  have hβπ : ∀ t y, β t (ι (π y)) = ι (π (y * g.coeff t)) := by
    intro t y
    rw [hβ]
    congr 1
    apply Subtype.ext
    rw [hρ, hπ, hπ, mul_assoc, mul_assoc, hεc]
  have hinj : ∀ t, P t → Function.Injective (β t) := by
    intro t ht
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨_, ⟨⟨x, rfl⟩, hxK⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
    have hx : ι (ρ t x) = 0 := by rw [← hβ]; exact hxK
    have hx' : ρ t x = 0 := hι.injective_map (by rw [hx, map_zero])
    have : (x : R) = 0 := ht x ((memN _).mp x.property) (by rw [← hρ, hx']; rfl)
    exact hx0 (by rw [show x = 0 from Subtype.ext this, map_zero])
  have hessK : ∀ t, Ess t → EssKer (β t) := by
    intro t ht x hx
    have hne : (Submodule.span R {x}) ≠ ⊥ := by
      rwa [Ne, Submodule.span_singleton_eq_bot]
    obtain ⟨_, ⟨⟨y, rfl⟩, hyK⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyK
    have hy0' : (y : R) ≠ 0 := fun h => hy0 (by rw [show y = 0 from Subtype.ext h, map_zero])
    obtain ⟨s, hs0, hs⟩ := ht y ((memN _).mp y.property) hy0'
    have hsy : (s * c) • x = ι (s • y) := by rw [mul_smul, hc, map_smul]
    refine ⟨s * c, ?_, ?_⟩
    · rw [hsy]
      intro h
      apply hs0
      have := hι.injective_map (h.trans (map_zero ι).symm)
      exact congrArg Subtype.val this
    · rw [hsy, hβ]
      have : ρ t (s • y) = 0 := Subtype.ext (by rw [hρ]; exact hs)
      rw [this, map_zero]
  -- the triangular system
  exfalso
  set n := f.natDegree + 1 with hn
  let C : ℕ → ℕ → E →ₗ[R] E := fun l i => if i ≤ k + l then β (k + l - i) else 0
  have hdiag : ∀ l < n, Function.Injective (C l l) := by
    intro l _
    simp only [C, show l ≤ k + l by omega, ite_true, show k + l - l = k by omega]
    exact hinj k hk
  have hlow : ∀ l < n, ∀ i < l, EssKer (C l i) := by
    intro l _ i hi
    simp only [C, show i ≤ k + l by omega, ite_true]
    exact hessK _ (hk_max _ (by omega))
  have hsys : ∀ l < n, ∑ i ∈ Finset.range n, C l i (ι (π (f.coeff i))) = 0 := by
    intro l _
    have hcoeff : (f * g).coeff (k + l) = 0 := by rw [hfg, Polynomial.coeff_zero]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    set F : ℕ → R := fun i => if i ≤ k + l then f.coeff i * g.coeff (k + l - i) else 0 with hF
    have hterm : ∀ i, C l i (ι (π (f.coeff i))) = (ι ∘ₗ π) (F i) := by
      intro i
      simp only [C, hF]
      split_ifs <;> simp [hβπ]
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
  have hv := eq_zero_of_triangular hι.injective_module n C (fun i => ι (π (f.coeff i)))
    hdiag hlow hsys
  apply hi₀
  by_cases hi : i₀ < n
  · have h1 : π (f.coeff i₀) = 0 := hι.injective_map (by rw [hv i₀ hi, map_zero])
    rw [← hπ, h1]
    rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

end AbelianCSMcCoy

variable {R : Type u} [Ring R]

/-- **`T_100865`** (DaRT row `0:40 ∧ 2:110 ⟹ 2:156`): an Abelian left CS ring is left McCoy. -/
@[dart_ring_theorem]
theorem T_100865 : P_40 R ∧ P_110.left R → P_156.left R :=
  fun ⟨h40, h110⟩ => AbelianCSMcCoy.T_100865_left h40 h110

/-- The mirror (`0:40 ∧ 3:110 ⟹ 3:156`), applied by the engine since the row is
`symmetric: false`. -/
theorem T_100865_right : P_40 R ∧ P_110.right R → P_156.right R :=
  fun ⟨h40, h110⟩ => AbelianCSMcCoy.T_100865_left (R := Rᵐᵒᵖ) (P_40.symmetric h40) h110

end DartLean
