module

public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_9.Def

@[expose] public section

universe u

namespace DartLean

/-! # Countable FI-injective rings

This repo's `P_108.left` is FI-injectivity for left ideals (homomorphisms `I → R` with finitely
generated image extend to right multiplications).

1. **Counting** (`FIInjectiveCountable.exists_injective_set`).  Let `I₀ = R g, I₁, I₂, …` be an
   independent family of left ideals with nonzero maps `hₙ : Iₙ₊₁ → R` landing in `R g`.  For
   `B ⊆ ℕ` the map on `⨁ Iₙ` that is the identity on `I₀`, `hₙ` on `Iₙ₊₁` (`n ∈ B`) and `0`
   otherwise has image `R g`; left FI-injectivity makes it right multiplication by some `c_B`,
   and `B ↦ c_B` is injective.  So `|R| ≥ 2^ℵ₀`.
2. **Finite uniform dimension**
   (`FIInjectiveCountable.P_85_left_of_countable_of_prime_of_P_108_left`).  A countable prime
   left FI-injective ring has finite left uniform dimension: for an independent family `(f n)` of
   nonzero left ideals pick `0 ≠ g ∈ f 0`, `y n ∈ f n` and `t n ∈ R g` with `y n * t n ≠ 0`
   (primeness), and apply (1) to `R g, f 1, f 2, …` with `hₙ = (· * t (n + 1))`.  Simple rings are
   prime (`FIInjectiveCountable.P_9_of_isSimpleRing`).
3. **Stable finiteness** (`FIInjectiveCountable.modDF_hull`,
   `FIInjectiveCountable.isStablyFiniteRing`).  For countable left FI-injective `R`, the injective
   hull `E` of `_R R` is directly finite: if `E ≅ S` for a proper summand `E = S ⊕ T`, with
   `γ : E ≅ S ↪ E` the `γⁿ T` are independent; pick `0 ≠ g ∈ R ∩ T` and put
   `Iₙ = R ∩ γⁿ(R g)`, `hₙ = (γⁿ|_R)⁻¹ : Iₙ → R g`, contradicting (1).  Hence `R` is stably finite
   (`InjectiveStablyFinite.isStablyFiniteRing_of_modDF`).
-/

namespace FIInjectiveCountable

open QuasiContIC InjectiveStablyFinite

variable {R : Type u} [Ring R]

/-- **The counting step.**  In a left FI-injective ring, an independent family
`I₀ = R g, I₁, …` of left ideals carrying nonzero maps `I (n + 1) → R g` yields an injection
`Set ℕ ↪ R`. -/
theorem exists_injective_set (hFI : P_108.left R) (I : ℕ → Submodule R R) (hind : iSupIndep I)
    (g : R) (hI0 : I 0 = R ∙ g) (h : ∀ n, I (n + 1) →ₗ[R] R) (hh : ∀ n z, h n z ∈ R ∙ g)
    (hne : ∀ n, h n ≠ 0) : ∃ F : Set ℕ → R, Function.Injective F := by
  classical
  have hFI' : ∀ (T : Ideal R) (f : T →ₗ[R] R), (LinearMap.range f).FG →
      IdealHomExtension.Extends f := hFI
  let comps : Set ℕ → ∀ n, I n →ₗ[R] R := fun B n =>
    Nat.casesOn (motive := fun n => I n →ₗ[R] R) n (I 0).subtype
      (fun k => if k ∈ B then h k else 0)
  have hcomps : ∀ B n (z : I n), comps B n z ∈ R ∙ g := by
    intro B n z
    cases n with
    | zero =>
      change (z : R) ∈ R ∙ g
      rw [← hI0]; exact z.property
    | succ k =>
      change (if k ∈ B then h k else 0) z ∈ R ∙ g
      split_ifs
      · exact hh k z
      · exact Submodule.zero_mem _
  let L := DFinsupp.lsum ℕ fun n => (I n).subtype
  let E₀ := LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ n, I n := (Submodule.iSup_eq_range_dfinsupp_lsum I).symm
  let E' : (Π₀ n, I n) ≃ₗ[R] ↥(⨆ n, I n) := E₀.trans (LinearEquiv.ofEq _ _ hrange)
  let φ : Set ℕ → (↥(⨆ n, I n) →ₗ[R] R) := fun B =>
    (DFinsupp.lsum ℕ (comps B)).comp E'.symm.toLinearMap
  have hmemI : ∀ n {z : R}, z ∈ I n → z ∈ ⨆ k, I k := fun n _ hz => Submodule.mem_iSup_of_mem n hz
  have hE' : ∀ n (z : R) (hz : z ∈ I n),
      E'.symm ⟨z, hmemI n hz⟩ = DFinsupp.single n ⟨z, hz⟩ := by
    intro n z hz
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change z = L (DFinsupp.single n ⟨z, hz⟩)
    simp [L]
  have hφ : ∀ B n (z : R) (hz : z ∈ I n), φ B ⟨z, hmemI n hz⟩ = comps B n ⟨z, hz⟩ := by
    intro B n z hz
    change DFinsupp.lsum ℕ (comps B) (E'.symm ⟨z, hmemI n hz⟩) = _
    rw [hE' n z hz, DFinsupp.lsum_single]
  have hgI : g ∈ I 0 := by rw [hI0]; exact Submodule.mem_span_singleton_self g
  have hFG : ∀ B, (LinearMap.range (φ B)).FG := by
    intro B
    have hle : LinearMap.range (φ B) ≤ R ∙ g := by
      rintro _ ⟨x, rfl⟩
      change DFinsupp.lsum ℕ (comps B) (E'.symm x) ∈ R ∙ g
      induction E'.symm x using DFinsupp.induction with
      | h0 => simp
      | ha i b p _ _ ih =>
        rw [map_add, DFinsupp.lsum_single]
        exact add_mem (hcomps B i b) ih
    have hge : R ∙ g ≤ LinearMap.range (φ B) := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨⟨g, hmemI 0 hgI⟩, by rw [hφ B 0 g hgI]; rfl⟩
    rw [le_antisymm hle hge]
    exact Submodule.fg_span_singleton g
  choose G hG using fun B => hFI' _ (φ B) (hFG B)
  refine ⟨fun B => G B 1, fun A B hAB => ?_⟩
  have hGeq : ∀ r : R, G A r = G B r := fun r => by
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul]
    exact congrArg (r • ·) hAB
  ext k
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp (hne k)
  have hval : ∀ X : Set ℕ, G X z = if k ∈ X then h k z else 0 := fun X => by
    rw [hG X _ (hmemI _ z.property), hφ X (k + 1) _ z.property]
    change (if k ∈ X then h k else 0) z = _
    split_ifs <;> rfl
  have h' := hGeq z
  rw [hval, hval] at h'
  constructor <;> intro hmem
  · by_contra hBk
    simp only [hmem, hBk, ↓reduceIte] at h'
    exact hz h'
  · by_contra hAk
    simp only [hmem, hAk, ↓reduceIte] at h'
    exact hz h'.symm

/-- **The injective hull of a countable left FI-injective ring is directly finite.** -/
theorem modDF_hull [Countable R] (hFI : P_108.left R) {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R →ₗ[R] E} (hhull : IsInjectiveHull ι) : ModDF R E := by
  rintro S ⟨T, hST⟩ ⟨φ⟩
  by_contra hS
  have hT : T ≠ ⊥ := by
    rintro rfl; exact hS (by simpa using hST.sup_eq_top)
  have hι := hhull.injective_map
  have hess := hhull.essential_range
  let γ : Module.End R E := S.subtype ∘ₗ φ.toLinearMap
  have hγ : Function.Injective γ := S.injective_subtype.comp φ.injective
  have hγn : ∀ n : ℕ, Function.Injective (γ ^ n) := fun n => by
    rw [FunLike.coe_pow_eq_iterate]; exact hγ.iterate n
  have hrange : LinearMap.range γ = S := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let F : ℕ → Submodule R E := fun n => T.map (γ ^ n)
  let X : ℕ → Submodule R E := fun n => LinearMap.range (γ ^ n)
  have hXsucc : ∀ n, X (n + 1) = S.map (γ ^ n) := fun n => by
    simp only [X]
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.range_comp, hrange]
  have hindep : iSupIndep F := by
    refine iSupIndep_of_chain F X (fun n => LinearMap.map_le_range) (fun n => ?_) (fun n => ?_)
    · simp only [X]; rw [pow_succ, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
    · rw [hXsucc, disjoint_iff, ← Submodule.map_inf _ (hγn n), hST.symm.inf_eq_bot,
        Submodule.map_bot]
  -- a nonzero `g ∈ R` with `ι g ∈ T`
  obtain ⟨g, hg0, hgT⟩ : ∃ g : R, g ≠ 0 ∧ ι g ∈ T := by
    obtain ⟨x, ⟨⟨g, rfl⟩, hxT⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hess T hT)
    exact ⟨g, fun h => hx0 (by simp [h]), hxT⟩
  let κ : ℕ → R →ₗ[R] E := fun n => (γ ^ n) ∘ₗ ι
  have hκ : ∀ n, Function.Injective (κ n) := fun n => (hγn n).comp hι
  let I : ℕ → Submodule R R := fun n => ((R ∙ g).map (κ n)).comap ι
  have hIle : ∀ n, I n ≤ (F n).comap ι := fun n => by
    refine Submodule.comap_mono ?_
    change (R ∙ g).map ((γ ^ n) ∘ₗ ι) ≤ T.map (γ ^ n)
    rw [Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.mpr
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hgT))
  have hind : iSupIndep I := (iSupIndep_comap ι hι hindep).mono hIle
  have hI0 : I 0 = R ∙ g := by
    change ((R ∙ g).map ((γ ^ 0) ∘ₗ ι)).comap ι = R ∙ g
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_comp,
      Submodule.comap_map_eq_of_injective hι]
  -- the return maps `I (n + 1) → R g`
  have hmem : ∀ n (z : I n), ι z ∈ LinearMap.range (κ n) := fun n z => by
    obtain ⟨w, -, hw⟩ := Submodule.mem_map.mp z.property
    exact ⟨w, hw⟩
  let e : ∀ n, R ≃ₗ[R] LinearMap.range (κ n) := fun n => LinearEquiv.ofInjective _ (hκ n)
  let h : ∀ n, I (n + 1) →ₗ[R] R := fun n =>
    (e (n + 1)).symm.toLinearMap ∘ₗ ((ι ∘ₗ (I (n + 1)).subtype).codRestrict _ (hmem (n + 1)))
  have hh_eq : ∀ n (z : I (n + 1)) (w : R), κ (n + 1) w = ι z → h n z = w := by
    intro n z w hw
    change (e (n + 1)).symm ⟨ι z, hmem (n + 1) z⟩ = w
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext hw.symm
  have hh : ∀ n z, h n z ∈ R ∙ g := by
    intro n z
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp z.property
    rw [hh_eq n z w hwz]; exact hw
  have hne : ∀ n, h n ≠ 0 := by
    intro n hn
    have hκg : κ (n + 1) g ≠ 0 := fun h0 => hg0 (hκ (n + 1) (by rw [h0, map_zero]))
    obtain ⟨r, hr0, ⟨y, hy⟩⟩ :=
      exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hess) Submodule.mem_top hκg
    have hyI : y ∈ I (n + 1) := Submodule.mem_map.mpr
      ⟨r • g, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self g),
        by rw [map_smul, hy]⟩
    have h1 := hh_eq n ⟨y, hyI⟩ (r • g) (by rw [map_smul, hy])
    rw [hn, LinearMap.zero_apply] at h1
    exact hr0 (by rw [← map_smul, ← h1, map_zero])
  obtain ⟨Φ, hΦ⟩ := exists_injective_set hFI I hind g hI0 h hh hne
  obtain ⟨ψ, hψ⟩ := Countable.exists_injective_nat R
  exact Function.cantor_injective (fun B => ψ (Φ B)) (hψ.comp hΦ)

/-- **Countable ∧ left FI-injective ⟹ stably finite.** -/
theorem isStablyFiniteRing [Countable R] (hFI : P_108.left R) : IsStablyFiniteRing R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  exact isStablyFiniteRing_of_modDF hhull (modDF_hull hFI hhull)

/-- **Countable prime left FI-injective rings have finite left uniform dimension.**  Only
primeness is used (`y R g ≠ 0` for `y, g ≠ 0`), which is where the simple case used simplicity. -/
theorem P_85_left_of_countable_of_prime_of_P_108_left [Countable R] (hp : P_9 R)
    (hFI : P_108.left R) : P_85.left R := by
  classical
  rintro ⟨f, hne, hind⟩
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp (hne 0)
  let I : ℕ → Submodule R R := fun n => if n = 0 then R ∙ g else f n
  have hIle : I ≤ f := fun n => by
    by_cases hn : n = 0
    · subst hn
      simpa [I] using (Submodule.span_singleton_le_iff_mem _ _).mpr hg
    · simp [I, hn]
  have hI : ∀ k, I (k + 1) = f (k + 1) := fun k => ite_eq_right (Nat.succ_ne_zero k)
  -- witnesses `y (k + 1) ∈ f (k + 1)`, `t (k + 1) ∈ R g` with `y * t ≠ 0`
  have hwit : ∀ k : ℕ, ∃ y ∈ f (k + 1), ∃ t ∈ R ∙ g, y * t ≠ 0 := by
    intro k
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne (k + 1))
    have hp' : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := hp
    obtain ⟨r, hr⟩ : ∃ r : R, y * r * g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact (hp' y g hcon).elim hy0 hg0
    exact ⟨y, hy, r * g, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self g),
      by rwa [← mul_assoc]⟩
  choose y hy t ht hyt using hwit
  let h : ∀ k, I (k + 1) →ₗ[R] R := fun k =>
    (LinearMap.toSpanSingleton R R (t k)).comp (I (k + 1)).subtype
  have hh : ∀ k z, h k z ∈ R ∙ g := fun k z => Submodule.smul_mem _ (z : R) (ht k)
  have hne' : ∀ k, h k ≠ 0 := fun k h0 =>
    hyt k (LinearMap.congr_fun h0 ⟨y k, (hI k).symm ▸ hy k⟩)
  obtain ⟨Φ, hΦ⟩ := exists_injective_set hFI I (hind.mono hIle) g (ite_eq_left rfl) h hh hne'
  obtain ⟨ψ, hψ⟩ := Countable.exists_injective_nat R
  exact Function.cantor_injective (fun B => ψ (Φ B)) (hψ.comp hΦ)

/-- A simple ring is prime (`P_9`): for `y ≠ 0`, `R y R = R` reaches every nonzero `b` through
`R b`. -/
theorem P_9_of_isSimpleRing [IsSimpleRing R] : P_9 R := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have : Nontrivial (Submodule.span R {b}) := ⟨⟨⟨b, Submodule.mem_span_singleton_self b⟩, 0, by
    simpa [Subtype.ext_iff] using hb⟩⟩
  obtain ⟨m, hm⟩ := MaxRingIND.exists_smul_ne_zero_of_isSimpleRing
    (M := Submodule.span R {b}) ha
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp m.property
  apply hm
  apply Subtype.ext
  change a * (m : R) = 0
  rw [← hr, smul_eq_mul, ← mul_assoc]
  exact hab r

/-- **Countable simple left FI-injective rings have finite left uniform dimension** (the prime
case `P_85_left_of_countable_of_prime_of_P_108_left`, since simple rings are prime). -/
theorem P_85_left_of_countable_of_P_108_left [Countable R] [IsSimpleRing R]
    (hFI : P_108.left R) : P_85.left R :=
  P_85_left_of_countable_of_prime_of_P_108_left P_9_of_isSimpleRing hFI

/-- Right-handed mirror of `P_85_left_of_countable_of_prime_of_P_108_left`. -/
theorem P_85_right_of_countable_of_prime_of_P_108_right [Countable R] (hp : P_9 R)
    (hFI : P_108.right R) : P_85.right R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact P_85_left_of_countable_of_prime_of_P_108_left (R := Rᵐᵒᵖ) (P_9.symmetric hp) hFI

/-- Right-handed mirror of `P_85_left_of_countable_of_P_108_left`. -/
theorem P_85_right_of_countable_of_P_108_right [Countable R] [IsSimpleRing R]
    (hFI : P_108.right R) : P_85.right R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact P_85_left_of_countable_of_P_108_left (R := Rᵐᵒᵖ) hFI

end FIInjectiveCountable

/-- **Rule lead** (side `2`): *simple ∧ countable ∧ left FI-injective ⟹ left finite uniform
dimension*. -/
theorem P_85_left_of_P_3_of_P_149_of_P_108_left {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_108.left R → P_85.left R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact FIInjectiveCountable.P_85_left_of_countable_of_P_108_left hm

/-- **Rule lead** (side `3`): *simple ∧ countable ∧ right FI-injective ⟹ right finite uniform
dimension*. -/
theorem P_85_right_of_P_3_of_P_149_of_P_108_right {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_108.right R → P_85.right R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact FIInjectiveCountable.P_85_right_of_countable_of_P_108_right hm

end DartLean
