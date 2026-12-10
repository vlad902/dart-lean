module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

/-! # Projectivity from essential sums of local summands in FPF rings

Left-handed throughout.  `ε` is a complete orthogonal family of local idempotents of a left FPF
ring `R`, so each `R εᵢ` is uniform (`InjectivityRules.uniform_of_fpf`, Faith–Page 2.1A).

* `projective_of_uniform` — **a finitely generated uniform module `N` containing a copy `R x` of
  some `R εᵢ` is `≅ R εᵢ`, hence projective.**  `N × R f` (with `f` the sum of the `εⱼ` with
  `R εⱼ ≇ R εᵢ`) is faithful, so `R εᵢ` splits off it (FPF); it cannot split off `R f`, so it
  splits off `N`, and uniformity makes the splitting an isomorphism.  (This is the cancellation
  step behind Faticoni 1987, Lemma 2.1(a), with no basic ring and no Krull–Schmidt.)
* `projective_of_isEssential` — **a finitely generated module with an essential submodule
  `⊕ₖ R xₖ`, `R xₖ ≅ R ε_{σ k}`, is projective.**  Induct on the number of summands: a submodule
  `C` maximal among those containing the first `m` summands and missing the last one has
  `N ⧸ C` uniform with essential `R x̄_last`, so `N ⧸ C` is projective, `N ≅ C × N ⧸ C`, and `C`
  satisfies the hypothesis with `m` summands.
-/

universe u

namespace DartLean

namespace SPFPFCS

open InjectivityRules

variable {R : Type u} [Ring R]

/-- `e • x = x` from the annihilator condition `ann x = ann e`. -/
theorem smul_eq_of_ann {M : Type*} [AddCommGroup M] [Module R M] {e : R}
    (he : IsIdempotentElem e) {x : M} (hx : ∀ r : R, r • x = 0 ↔ r * e = 0) : e • x = x := by
  have h := (hx (1 - e)).2 (by rw [sub_mul, one_mul, he.eq, sub_self])
  rw [sub_smul, one_smul, sub_eq_zero] at h
  exact h.symm

section Family

variable {n : ℕ} {ε : Fin n → R}

/-- **Uniformity of a cyclic module `R x ≅ R εᵢ`.** -/
theorem eq_bot_or_eq_bot_of_le_span (hFPF : P_79.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) (i : Fin n)
    {M : Type*} [AddCommGroup M] [Module R M] {x : M}
    (hx : ∀ r : R, r • x = 0 ↔ r * ε i = 0) {D₁ D₂ : Submodule R M}
    (h₁ : D₁ ≤ R ∙ x) (h₂ : D₂ ≤ R ∙ x) (h : D₁ ⊓ D₂ = ⊥) : D₁ = ⊥ ∨ D₂ = ⊥ := by
  have hei := (hloc i).isIdempotentElem
  have hex := smul_eq_of_ann hei hx
  have key : ∀ {D : Submodule R M}, D ≤ R ∙ x →
      (∀ y ∈ Ideal.span {ε i} ⊓ D.comap (LinearMap.toSpanSingleton R M x), y = 0) →
      D = ⊥ := by
    intro D hD hI
    rw [eq_bot_iff]
    intro d hd
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hD hd)
    have hmem : s * ε i ∈ Ideal.span {ε i} ⊓ D.comap (LinearMap.toSpanSingleton R M x) := by
      refine Submodule.mem_inf.mpr ⟨Ideal.mul_mem_left _ s (Ideal.subset_span rfl), ?_⟩
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, mul_smul, hex]
      exact hd
    have h0 := hI _ hmem
    rw [Submodule.mem_bot, ← hex, ← mul_smul, h0, zero_smul]
  rcases uniform_of_fpf hFPF hc hloc i
    (I := Ideal.span {ε i} ⊓ D₁.comap (LinearMap.toSpanSingleton R M x))
    (K := Ideal.span {ε i} ⊓ D₂.comap (LinearMap.toSpanSingleton R M x))
    (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hy.1)
    (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hy.1)
    (fun y hy1 hy2 => by
      have hy : y • x ∈ D₁ ⊓ D₂ := by
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · have h' : (LinearMap.toSpanSingleton R M x) y ∈ D₁ := hy1.2
          rwa [LinearMap.toSpanSingleton_apply] at h'
        · have h' : (LinearMap.toSpanSingleton R M x) y ∈ D₂ := hy2.2
          rwa [LinearMap.toSpanSingleton_apply] at h'
      rw [h, Submodule.mem_bot] at hy
      rw [← (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hy1.1]
      exact (hx y).1 hy) with h | h
  · exact Or.inl (key h₁ h)
  · exact Or.inr (key h₂ h)

/-- **FPF cancellation.**  A finitely generated uniform module containing a copy `R x ≅ R εᵢ` is
isomorphic to `R εᵢ`, hence projective. -/
theorem projective_of_uniform (hFPF : P_79.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) (i : Fin n)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hU : ∀ A B : Submodule R N, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥) {x : N}
    (hx : ∀ r : R, r • x = 0 ↔ r * ε i = 0) : Module.Projective R N := by
  classical
  set e := ε i with hedef
  have hei := (hloc i).isIdempotentElem
  set S : Finset (Fin n) := Finset.univ.filter
    (fun j => IsEmpty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R)))) with hS
  set f : R := ∑ j ∈ S, ε j with hfdef
  have hf : IsIdempotentElem f := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hfε : ∀ j ∈ S, f * ε j = ε j := fun j hj => by
    simp [hfdef, Finset.sum_mul, hc.toOrthogonalIdempotents.mul_eq, hj]
  have hεf : ∀ j ∈ S, ε j * f = ε j := fun j hj => hc.toOrthogonalIdempotents.mul_sum_of_mem hj
  set M := N × ↥(Ideal.span ({f} : Set R))
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    have hrf : r * f = 0 := by
      have := congrArg (fun m : M => (m.2 : R)) (hz (0, ⟨f, Ideal.mem_span_singleton_self _⟩))
      exact this
    have hre : ∀ a : R, a * e = a → r * a = 0 := fun a ha => by
      have h1 : (r * a) • x = 0 := by
        have h2 : r • (a • x) = 0 := congrArg Prod.fst (hz (a • x, 0))
        rwa [← mul_smul] at h2
      rw [← ha, ← mul_assoc]
      exact (hx _).1 h1
    have hrj : ∀ j, r * ε j = 0 := by
      intro j
      by_cases hj : j ∈ S
      · rw [← hfε j hj, ← mul_assoc, hrf, zero_mul]
      · have hne : Nonempty
            (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R))) := by
          by_contra hcon
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_nonempty_iff.mp hcon⟩)
        obtain ⟨φ⟩ := hne
        set a : R := (φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ : R) with hadef
        have hae : a * e = a := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (φ _).property
        have hab : ε j = a * (φ.symm ⟨e, Ideal.mem_span_singleton_self _⟩ : R) := by
          have h0 : φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ = a • ⟨e, Ideal.mem_span_singleton_self _⟩ :=
            Subtype.ext (by change a = a * e; exact hae.symm)
          have := congrArg Subtype.val (φ.symm_apply_apply ⟨ε j, Ideal.mem_span_singleton_self _⟩)
          rw [h0, map_smul] at this
          exact this.symm
        rw [hab, ← mul_assoc, hre a hae, zero_mul]
    calc r = r * ∑ j, ε j := by rw [hc.complete, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => hrj j
  obtain ⟨θ, ρ, hρθ⟩ := FaithPage.exists_split_of_trace (hloc i)
    (FaithPage.exists_trace_eq_one (hFPF M inferInstance hF))
  rcases FaithPage.exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  · have hinj : Function.Injective ρ' := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      have hr : LinearMap.range θ' ≠ ⊥ := by
        intro hbot
        have h0 : θ' ⟨e, Ideal.mem_span_singleton_self e⟩ = 0 := by
          have : θ' ⟨e, Ideal.mem_span_singleton_self e⟩ ∈ LinearMap.range θ' :=
            LinearMap.mem_range_self _ _
          rw [hbot] at this
          exact this
        have := h' ⟨e, Ideal.mem_span_singleton_self e⟩
        rw [h0, map_zero] at this
        exact (hloc i).ne_zero (congrArg Subtype.val this).symm
      apply hU _ _ hne hr
      rw [eq_bot_iff]
      rintro y ⟨hy1, ⟨z, rfl⟩⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, h'] at hy1
      rw [hy1, map_zero]
      exact Submodule.zero_mem _
    have hsurj : Function.Surjective ρ' := fun y => ⟨θ' y, h' y⟩
    have : Module.Projective R ↥(Ideal.span ({e} : Set R)) :=
      Module.Projective.of_split (Ideal.span ({e} : Set R)).subtype (FaithPage.mulRightSelf hei)
        (LinearMap.ext fun y => Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp y.property))
    exact Module.Projective.of_equiv' (LinearEquiv.ofBijective ρ' ⟨hinj, hsurj⟩).symm
  · exfalso
    obtain ⟨j, θ₃, ρ₃, h₃⟩ := FaithPage.exists_split_of_sum_idem (hloc i) hf
      (u := fun j : S => ε j) (fun j => hc.toOrthogonalIdempotents.idem j) (fun j => hεf j j.property)
      (by rw [Finset.sum_coe_sort S ε]) θ' ρ' h'
    obtain ⟨ψ⟩ := FaithPage.nonempty_linearEquiv_of_split (hloc i) (hloc j) θ₃ ρ₃ h₃
    exact (Finset.mem_filter.mp j.property).2.false ψ.symm

/-- **Projectivity from an essential direct sum of principal indecomposables.** -/
theorem projective_of_isEssential (hFPF : P_79.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) :
    ∀ (m : ℕ) {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
      (σ : Fin m → Fin n) (x : Fin m → N),
      (∀ k r, r • x k = 0 ↔ r * ε (σ k) = 0) →
      (∀ c : Fin m → R, ∑ k, c k • x k = 0 → ∀ k, c k • x k = 0) →
      IsEssential (Submodule.span R (Set.range x)) → Module.Projective R N := by
  intro m
  induction m with
  | zero =>
    intro N _ _ _ σ x _ _ hess
    have htop : (⊤ : Submodule R N) = ⊥ := by
      by_contra h
      have := hess ⊤ h
      rw [Set.range_eq_empty x, Submodule.span_empty, bot_inf_eq] at this
      exact this rfl
    have hsub : ∀ y : N, y = 0 := fun y => by
      have : y ∈ (⊤ : Submodule R N) := trivial
      rw [htop] at this
      exact this
    exact Module.Projective.of_split (0 : N →ₗ[R] R) 0
      (LinearMap.ext fun y => (hsub _).trans (hsub y).symm)
  | succ m ih =>
    intro N _ _ _ σ x hx hind hess
    set A : Submodule R N := R ∙ x (Fin.last m) with hAdef
    set P' : Submodule R N := Submodule.span R (Set.range (fun k : Fin m => x k.castSucc))
      with hP'def
    have hxA : x (Fin.last m) ∈ A := Submodule.mem_span_singleton_self _
    have hAP : Disjoint A P' := by
      rw [disjoint_iff, eq_bot_iff]
      rintro z ⟨hzA, hzP⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzA
      obtain ⟨c, hcz⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hzP
      have h0 := hind (Fin.lastCases (-a) c) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hcz, neg_smul, add_neg_cancel])
      have := h0 (Fin.last m)
      simp only [Fin.lastCases_last, neg_smul, neg_eq_zero] at this
      rw [Submodule.mem_bot]
      exact this
    obtain ⟨C, hPC, hmax⟩ := exists_maximal_disjoint_of_le hAP
    have hAC : A ⊓ C = ⊥ := hmax.1.eq_bot
    have hmkC : ∀ y : N, C.mkQ y = 0 ↔ y ∈ C := fun y => Submodule.Quotient.mk_eq_zero C
    set xb : N ⧸ C := C.mkQ (x (Fin.last m)) with hxbdef
    have hxb : ∀ r : R, r • xb = 0 ↔ r * ε (σ (Fin.last m)) = 0 := by
      intro r
      rw [← hx]
      constructor
      · intro h
        have hmem : r • x (Fin.last m) ∈ A ⊓ C := by
          refine Submodule.mem_inf.mpr ⟨Submodule.smul_mem _ _ hxA, ?_⟩
          rw [← hmkC, map_smul]
          exact h
        rw [hAC, Submodule.mem_bot] at hmem
        exact hmem
      · intro h
        rw [hxbdef, ← map_smul, h, map_zero]
    -- `R x̄` is essential in `N ⧸ C`
    have hessb : ∀ B : Submodule R (N ⧸ C), B ≠ ⊥ → B ⊓ (R ∙ xb) ≠ ⊥ := by
      intro B hB hcon
      apply hB
      have hdisj : Disjoint A (B.comap C.mkQ) := by
        rw [disjoint_iff, eq_bot_iff]
        rintro y ⟨hyA, hyB⟩
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hyA
        have hmem : C.mkQ (s • x (Fin.last m)) ∈ B ⊓ (R ∙ xb) :=
          ⟨hyB, by
            rw [map_smul]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
        rw [hcon, Submodule.mem_bot, hmkC] at hmem
        have hC : s • x (Fin.last m) ∈ A ⊓ C := ⟨Submodule.smul_mem _ _ hxA, hmem⟩
        rw [hAC] at hC
        exact hC
      have hle : B.comap C.mkQ ≤ C := hmax.2 hdisj (fun c hc => by
        rw [Submodule.mem_comap, (hmkC c).2 hc]
        exact B.zero_mem)
      rw [eq_bot_iff]
      intro b hb
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective C b
      exact (Submodule.mem_bot R).mpr ((hmkC y).2 (hle hb))
    have hU : ∀ B₁ B₂ : Submodule R (N ⧸ C), B₁ ≠ ⊥ → B₂ ≠ ⊥ → B₁ ⊓ B₂ ≠ ⊥ := by
      intro B₁ B₂ h₁ h₂ hcon
      rcases eq_bot_or_eq_bot_of_le_span hFPF hc hloc (σ (Fin.last m)) hxb
        (D₁ := B₁ ⊓ (R ∙ xb)) (D₂ := B₂ ⊓ (R ∙ xb)) inf_le_right inf_le_right
        (by
          rw [eq_bot_iff]
          intro z hz
          have : z ∈ B₁ ⊓ B₂ := ⟨hz.1.1, hz.2.1⟩
          rwa [hcon] at this) with h | h
      · exact hessb B₁ h₁ h
      · exact hessb B₂ h₂ h
    have hQproj : Module.Projective R (N ⧸ C) :=
      projective_of_uniform hFPF hc hloc (σ (Fin.last m)) hU hxb
    obtain ⟨s, hs⟩ := Module.projective_lifting_property C.mkQ LinearMap.id
      (Submodule.mkQ_surjective C)
    have hs' : ∀ q, C.mkQ (s q) = q := fun q => congrArg (fun g => g q) hs
    have hpC : ∀ y : N, y - s (C.mkQ y) ∈ C := fun y => by
      rw [← hmkC, map_sub, hs', sub_self]
    let pC : N →ₗ[R] C :=
      LinearMap.codRestrict C (LinearMap.id - s ∘ₗ C.mkQ) (fun y => hpC y)
    have hpCsurj : Function.Surjective pC := fun c => ⟨c, Subtype.ext (by
      change (c : N) - s (C.mkQ c) = c
      rw [(hmkC c).2 c.property, map_zero, sub_zero])⟩
    have : Module.Finite R C := Module.Finite.of_surjective pC hpCsurj
    -- the data for `C`
    let y : Fin m → C := fun k => ⟨x k.castSucc, hPC (Submodule.subset_span ⟨k, rfl⟩)⟩
    have hy : ∀ k r, r • y k = 0 ↔ r * ε ((σ ∘ Fin.castSucc) k) = 0 := fun k r => by
      rw [Function.comp_apply, ← hx k.castSucc, ← Submodule.coe_eq_zero, Submodule.coe_smul]
    have hind' : ∀ c : Fin m → R, ∑ k, c k • y k = 0 → ∀ k, c k • y k = 0 := by
      intro c hc0 k
      have h0 := hind (Fin.lastCases 0 c) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul, add_zero]
        have := congrArg Subtype.val hc0
        simpa [y] using this)
      have := h0 k.castSucc
      simp only [Fin.lastCases_castSucc] at this
      exact Subtype.ext this
    have hPess : IsEssentialIn P' C := by
      refine ⟨hPC, fun K hKC hK0 hcon => ?_⟩
      have hle : Submodule.span R (Set.range x) ≤ A ⊔ P' := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        induction k using Fin.lastCases with
        | last => exact Submodule.mem_sup_left hxA
        | cast k => exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
      have h1 := (IsEssential.mono hle hess) K hK0
      apply h1
      have hmod : (A ⊔ P') ⊓ C = P' := by
        rw [sup_comm A P', sup_inf_assoc_of_le A hPC, hAC, sup_bot_eq]
      calc (A ⊔ P') ⊓ K = (A ⊔ P') ⊓ C ⊓ K := by rw [inf_assoc, inf_eq_right.mpr hKC]
        _ = ⊥ := by rw [hmod, hcon]
    have hess' : IsEssential (Submodule.span R (Set.range y)) := by
      refine isEssential_of_forall_exists_smul fun w hw0 => ?_
      have hw0' : (w : N) ≠ 0 := fun h => hw0 (Subtype.ext h)
      obtain ⟨r, hr0, hrP⟩ := exists_smul_mem_of_isEssentialIn hPess w.property hw0'
      refine ⟨r, fun h => hr0 (by rw [← Submodule.coe_smul, h, Submodule.coe_zero]), ?_⟩
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hrP
      refine (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨c, Subtype.ext ?_⟩
      rw [Submodule.coe_sum, Submodule.coe_smul, ← hc']
      rfl
    have : Module.Projective R C := ih (σ ∘ Fin.castSucc) y hy hind' hess'
    exact Module.Projective.of_split (LinearMap.prod pC C.mkQ) (LinearMap.coprod C.subtype s)
      (LinearMap.ext fun z => by
        change (z - s (C.mkQ z)) + s (C.mkQ z) = z
        rw [sub_add_cancel])

/-- `R (e + f) = R e ⊔ R f` for orthogonal idempotents. -/
theorem span_add_eq_sup {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    (Ideal.span {e + f} : Ideal R) = Ideal.span {e} ⊔ Ideal.span {f} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.subset_span rfl))
      (Submodule.mem_sup_right (Ideal.subset_span rfl))
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨e, by rw [mul_add, he.eq, hef, add_zero]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨f, by rw [mul_add, hf.eq, hfe, zero_add]⟩

end Family

end SPFPFCS

end DartLean
