module

public import DartLean.Slop.FreeField.Sylvester

@[expose] public section

/-! # Over a semifir every projective module is free

Main result: `free_of_projective_of_fg_free` — if every finitely generated left ideal of `R` is
free (e.g. `R` is a semifir, `P_15`), then every projective left `R`-module is free.

This is P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Theorem 2.3.2
(proved there via Kaplansky's theorem that projectives are direct sums of countably generated
ones, and Theorem 2.1.4 / Albrecht for the countably generated case). We give a self-contained
proof that folds Kaplansky's argument into a single Zorn's lemma:

* `free_of_extension` — a Zorn's-lemma criterion: if a class `𝒞` of submodules of `Q` contains
  `⊥`, is closed under sups of chains, and every `N ∈ 𝒞` other than `Q` extends inside `𝒞` by a
  nonzero free complement, then `Q` is free.
* `free_of_nat_chain` — the countable special case: an `ℕ`-chain `0 = Q₀ ≤ Q₁ ≤ ⋯` exhausting
  `Q` whose steps split off free complements.
* `exists_compl_of_ker` — a linear map `B → N` with kernel `A` and projective range splits:
  `B = A ⊕ D` with `D ≅ range`.
* `free_of_fg_of_basis` — a f.g. submodule of a free module is free (semifir).
* `free_range_of_countable` — (Albrecht/Cohn 2.1.4, semifir case) the image of an idempotent
  endomorphism of a free module `M` (basis `b`) which lies in the span of countably many basis
  vectors is free: filter by the spans of the first `n` basis vectors; each slice is f.g.
  (the kernel of `1 - ε` on a f.g. free module, split by projectivity of its f.g. range), so the
  next coordinate has f.g., hence free, image.
* `free_range_of_idempotent` — Kaplansky's argument: Zorn over the `e`-closed sets `S` of basis
  indices (`e(F S) ⊆ F S`); the slices `range e ⊓ F S` are closed under arbitrary sups, and every
  proper slice extends by a countable closure, the new part being isomorphic to the range of an
  idempotent supported on countably many basis vectors.
-/

namespace DartLean.SemifirProjectiveFree

open Submodule

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ## A Zorn's-lemma freeness criterion -/

/-- **Freeness by transfinite extension.** If a family `𝒞` of submodules of `Q` contains `⊥`, is
closed under sups of nonempty chains, and every `N ∈ 𝒞` with `N ≠ Q` has a free submodule `D`
independent of `N`, not contained in it, with `N ⊔ D ∈ 𝒞`, then `Q` is free. -/
theorem free_of_extension (Q : Submodule R M) (𝒞 : Set (Submodule R M)) (h0 : ⊥ ∈ 𝒞)
    (hsup : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → c.Nonempty → sSup c ∈ 𝒞)
    (hle : ∀ N ∈ 𝒞, N ≤ Q)
    (hstep : ∀ N ∈ 𝒞, N ≠ Q → ∃ D : Submodule R M, Module.Free R D ∧ Disjoint N D ∧
      N ⊔ D ∈ 𝒞 ∧ ¬ D ≤ N) :
    Module.Free R Q := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Module.Free.of_subsingleton' R Q
  let S : Set (Set M) := {B | LinearIndepOn R id B ∧ span R B ∈ 𝒞}
  have hS0 : (∅ : Set M) ∈ S := ⟨linearIndepOn_empty R id, by simpa using h0⟩
  obtain ⟨B, -, hB⟩ := zorn_subset_nonempty S (fun c hc hch hne => by
    refine ⟨⋃₀ c, ⟨linearIndepOn_sUnion_of_directed hch.directedOn fun a ha => (hc ha).1, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    have hspan : span R (⋃₀ c) = sSup ((span R ·) '' c) := by
      rw [Set.sUnion_eq_biUnion, span_iUnion₂, sSup_image]
    rw [hspan]
    refine hsup _ (by rintro _ ⟨s, hs, rfl⟩; exact (hc hs).2) ?_ (hne.image _)
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ -
    rcases hch.total hs ht with h | h
    · exact Or.inl (span_mono h)
    · exact Or.inr (span_mono h)) ∅ hS0
  obtain ⟨⟨hBli, hBC⟩, hBmax⟩ := hB
  have hBQ : span R B = Q := by
    by_contra hne
    obtain ⟨D, hDfree, hdisj, hsupC, hnle⟩ := hstep _ hBC hne
    let C := Module.Free.chooseBasis R D
    let C' : Set M := Set.range fun i => (C i : M)
    have hli : LinearIndependent R (D.subtype ∘ C) :=
      LinearIndependent.map' C.linearIndependent D.subtype (ker_subtype D)
    have hC'li : LinearIndepOn R id C' := (linearIndepOn_id_range_iff hli.injective).mpr hli
    have hC'span : span R C' = D := by
      have : C' = D.subtype '' Set.range C := by
        rw [← Set.range_comp]; rfl
      rw [this, span_image, C.span_eq, Submodule.map_top, range_subtype]
    have hmem : B ∪ C' ∈ S := by
      refine ⟨hBli.id_union hC'li (by rwa [hC'span]), ?_⟩
      rwa [span_union, hC'span]
    have := hBmax hmem Set.subset_union_left
    have hC'B : C' ⊆ B := fun x hx => this (Or.inr hx)
    exact hnle (hC'span ▸ span_mono hC'B)
  subst hBQ
  have h := Module.Free.of_basis (Module.Basis.span hBli.linearIndependent)
  simp only [id] at h
  exact Module.Free.of_equiv (LinearEquiv.ofEq (span R (Set.range fun x : B => (x : M))) (span R B)
    (by rw [Subtype.range_coe]))

/-- **Countable chains.** If `0 = Q₀ ≤ Q₁ ≤ ⋯` exhausts `Q` and each `Qₙ₊₁ = Qₙ ⊕ Dₙ` with `Dₙ`
free, then `Q` is free. -/
theorem free_of_nat_chain (Q : Submodule R M) (Qn : ℕ → Submodule R M) (hmono : Monotone Qn)
    (h0 : Qn 0 = ⊥) (hsup : ⨆ n, Qn n = Q)
    (hstep : ∀ n, ∃ D : Submodule R M, Module.Free R D ∧ Disjoint (Qn n) D ∧ Qn n ⊔ D = Qn (n + 1)) :
    Module.Free R Q := by
  classical
  have hleQ : ∀ n, Qn n ≤ Q := fun n => hsup ▸ le_iSup Qn n
  refine free_of_extension Q {N | N = Q ∨ ∃ n, N = Qn n} (Or.inr ⟨0, h0.symm⟩) ?_ ?_ ?_
  · intro c hc _ hne
    by_cases hQ : Q ∈ c
    · refine Or.inl (le_antisymm (sSup_le fun N hN => ?_) (le_sSup hQ))
      rcases hc hN with rfl | ⟨n, rfl⟩
      exacts [le_rfl, hleQ n]
    by_cases hall : ∀ m, ∃ N ∈ c, Qn m ≤ N
    · refine Or.inl (le_antisymm (sSup_le fun N hN => ?_) ?_)
      · rcases hc hN with rfl | ⟨n, rfl⟩
        exacts [le_rfl, hleQ n]
      · rw [← hsup]
        refine iSup_le fun m => ?_
        obtain ⟨N, hN, hle⟩ := hall m
        exact hle.trans (le_sSup hN)
    push Not at hall
    obtain ⟨m, hm⟩ := hall
    have hidx : ∀ N ∈ c, ∃ n < m, N = Qn n := by
      intro N hN
      rcases hc hN with rfl | ⟨n, rfl⟩
      · exact absurd hN hQ
      refine ⟨n, ?_, rfl⟩
      by_contra h
      exact hm _ hN (hmono (not_lt.mp h))
    let A : Set ℕ := {n | Qn n ∈ c}
    have hAne : A.Nonempty := by
      obtain ⟨N, hN⟩ := hne
      obtain ⟨n, -, rfl⟩ := hidx N hN
      exact ⟨n, hN⟩
    have hAbdd : BddAbove A := ⟨m, fun n hn => by
      obtain ⟨k, hk, hkn⟩ := hidx _ hn
      by_contra h
      exact hm _ hn (hmono (not_le.mp h).le)⟩
    refine Or.inr ⟨sSup A, le_antisymm (sSup_le fun N hN => ?_) (le_sSup (Nat.sSup_mem hAne hAbdd))⟩
    obtain ⟨n, -, rfl⟩ := hidx N hN
    exact hmono (le_csSup hAbdd hN)
  · rintro N (rfl | ⟨n, rfl⟩)
    exacts [le_rfl, hleQ n]
  · rintro N (rfl | ⟨n, rfl⟩) hN
    · exact absurd rfl hN
    have hex : ∃ k, ¬ Qn k ≤ Qn n := by
      by_contra h
      push Not at h
      exact hN (le_antisymm (hleQ n) (hsup ▸ iSup_le h))
    let k := Nat.find hex
    have hk : ¬ Qn k ≤ Qn n := Nat.find_spec hex
    have hnk : n < k := by
      by_contra h
      exact hk (hmono (not_lt.mp h))
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hjn : Qn j = Qn n :=
      le_antisymm (by_contra fun h => Nat.find_min hex (show j < k by omega) h)
        (hmono (by omega))
    obtain ⟨D, hDf, hdisj, hsupD⟩ := hstep j
    rw [hjn] at hdisj hsupD
    refine ⟨D, hDf, hdisj, Or.inr ⟨j + 1, hsupD⟩, fun hD => hk ?_⟩
    rw [hj, ← hsupD]
    exact sup_le le_rfl hD

/-- A linear map `φ : B → N` on a submodule `B ⊇ A` with kernel exactly `A` and projective
range splits: `B = A ⊕ D` with `D ≅ range φ`. -/
theorem exists_compl_of_ker {A B : Submodule R M} (hAB : A ≤ B) {N : Type*} [AddCommGroup N]
    [Module R N] (φ : B →ₗ[R] N) (hker : ∀ x : B, φ x = 0 ↔ (x : M) ∈ A)
    [Module.Projective R (LinearMap.range φ)] :
    ∃ D : Submodule R M, Nonempty (D ≃ₗ[R] LinearMap.range φ) ∧ Disjoint A D ∧ A ⊔ D = B := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  have hs' : ∀ y, φ.rangeRestrict (s y) = y := fun y => LinearMap.congr_fun hs y
  have hsinj : Function.Injective s := fun a b h => by
    rw [← hs' a, ← hs' b, h]
  refine ⟨(LinearMap.range s).map B.subtype, ⟨((LinearMap.range s).equivMapOfInjective B.subtype
    B.injective_subtype).symm ≪≫ₗ (LinearEquiv.ofInjective s hsinj).symm⟩, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxA ⟨_, ⟨y, rfl⟩, rfl⟩
    have h1 : φ (s y) = 0 := (hker _).mpr hxA
    have h2 : (y : N) = 0 := by
      have : φ (s y) = (y : N) := congrArg Subtype.val (hs' y)
      rw [← this, h1]
    have : y = 0 := Subtype.ext h2
    simp [this]
  · refine le_antisymm (sup_le hAB (Submodule.map_subtype_le _ _)) fun x hx => ?_
    let b : B := ⟨x, hx⟩
    have hmem : ((b - s (φ.rangeRestrict b) : B) : M) ∈ A := by
      rw [← hker]
      have : φ (s (φ.rangeRestrict b)) = φ b := congrArg Subtype.val (hs' (φ.rangeRestrict b))
      rw [map_sub, this, sub_self]
    have : x = ((b - s (φ.rangeRestrict b) : B) : M) + (s (φ.rangeRestrict b) : M) := by simp [b]
    rw [this]
    exact Submodule.add_mem_sup hmem ⟨_, ⟨_, rfl⟩, rfl⟩

/-- Over a ring whose f.g. left ideals are free, every f.g. submodule of a free module is free. -/
theorem free_of_fg_of_basis (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) {ι : Type*}
    (b : Module.Basis ι R M) (N : Submodule R M) (hN : N.FG) : Module.Free R N := by
  classical
  obtain ⟨g, rfl⟩ := hN
  let s : Finset ι := g.biUnion fun x => (b.repr x).support
  have hsub : span R (g : Set M) ≤ span R (b '' (s : Set ι)) := by
    rw [span_le]
    intro x hx
    rw [SetLike.mem_coe, b.mem_span_image]
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨x, hx, hi⟩
  let φ : M →ₗ[R] (s → R) := LinearMap.pi fun i => b.coord i
  let ψ := φ ∘ₗ (span R (g : Set M)).subtype
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxs := b.mem_span_image.mp (hsub x.property)
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    apply b.repr.injective
    ext i
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ s
    · exact congrFun hx ⟨i, hi⟩
    · by_contra h
      exact hi (hxs (Finsupp.mem_support_iff.mpr h))
  have : Module.Finite R (span R (g : Set M)) := Module.Finite.span_finset R g
  have := DartLean.FreeField.semifir_free_fg_submodule_pi hfree (LinearMap.range ψ)
    (Module.Finite.iff_fg.mp (Module.Finite.range ψ))
  exact Module.Free.of_equiv (LinearEquiv.ofInjective ψ hψ).symm

/-! ## Coordinate projections of a free module -/

section Proj

variable {ι : Type*} (b : Module.Basis ι R M)

/-- The span of the basis vectors indexed by `U`. -/
noncomputable abbrev spanB (U : Set ι) : Submodule R M := span R (b '' U)

theorem mem_spanB {U : Set ι} {m : M} : m ∈ spanB b U ↔ ∀ i ∉ U, b.repr m i = 0 := by
  rw [spanB, b.mem_span_image]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · by_contra h'
    exact hi (h (Finsupp.mem_support_iff.mpr h'))
  · by_contra h'
    exact Finsupp.mem_support_iff.mp hi (h i h')

theorem spanB_mono {U V : Set ι} (h : U ⊆ V) : spanB b U ≤ spanB b V :=
  span_mono (Set.image_mono h)

/-- The coordinate projection onto the span of the basis vectors indexed by `U`. -/
noncomputable def proj (U : Set ι) : M →ₗ[R] M := by
  classical
  exact b.repr.symm.toLinearMap ∘ₗ (Finsupp.supported R R U).subtype ∘ₗ Finsupp.restrictDom R R U ∘ₗ
    b.repr.toLinearMap

open scoped Classical in
theorem repr_proj (U : Set ι) (m : M) (i : ι) :
    b.repr (proj b U m) i = if i ∈ U then b.repr m i else 0 := by
  classical
  simp [proj, Finsupp.restrictDom_apply, Finsupp.filter_apply]

theorem proj_mem (U : Set ι) (m : M) : proj b U m ∈ spanB b U := by
  rw [mem_spanB]
  intro i hi
  classical
  simp [repr_proj, hi]

theorem proj_eq_self {U : Set ι} {m : M} (hm : m ∈ spanB b U) : proj b U m = m := by
  classical
  apply b.ext_elem
  intro i
  rw [repr_proj]
  split_ifs with hi
  · rfl
  · exact ((mem_spanB b).mp hm i hi).symm

theorem proj_eq_zero {U : Set ι} {m : M} (hm : m ∈ spanB b Uᶜ) : proj b U m = 0 := by
  classical
  apply b.ext_elem
  intro i
  rw [repr_proj, map_zero, Finsupp.zero_apply]
  split_ifs with hi
  · exact (mem_spanB b).mp hm i (by simpa using hi)
  · rfl

theorem proj_eq_zero_iff {U : Set ι} {m : M} : proj b U m = 0 ↔ m ∈ spanB b Uᶜ := by
  classical
  refine ⟨fun h => (mem_spanB b).mpr fun i hi => ?_, proj_eq_zero b⟩
  have := congrArg (fun x => b.repr x i) h
  have hi' : i ∈ U := by simpa using hi
  simpa [repr_proj, hi'] using this

theorem proj_add_proj_compl (U : Set ι) (m : M) : proj b U m + proj b Uᶜ m = m := by
  classical
  apply b.ext_elem
  intro i
  rw [map_add, Finsupp.add_apply, repr_proj, repr_proj]
  by_cases hi : i ∈ U <;> simp [hi]

theorem proj_mem_inter {U V : Set ι} {m : M} (hm : m ∈ spanB b V) :
    proj b U m ∈ spanB b (U ∩ V) := by
  classical
  rw [mem_spanB]
  intro i hi
  rw [repr_proj]
  split_ifs with hU
  · exact (mem_spanB b).mp hm i fun hV => hi ⟨hU, hV⟩
  · rfl

theorem spanB_finite_fg {U : Set ι} (hU : U.Finite) : (spanB b U).FG :=
  fg_span (hU.image _)

end Proj

/-! ## The countable case (Albrecht; Cohn FIR Thm 2.1.4 for semifirs) -/

/-- **Countable case.** Over a ring whose f.g. left ideals are free, the range of an idempotent
endomorphism `ε` of a free module whose range lies in the span of countably many basis vectors
is free. -/
theorem free_range_of_countable (hfree : ∀ I : Ideal R, I.FG → Module.Free R I) {ι : Type*}
    (b : Module.Basis ι R M) (ε : M →ₗ[R] M) (hε : ∀ m, ε (ε m) = ε m) (T : Set ι)
    (hT : T.Countable) (hrange : LinearMap.range ε ≤ spanB b T) :
    Module.Free R (LinearMap.range ε) := by
  classical
  have : Countable T := hT.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat T
  let Tn : ℕ → Set ι := fun n => {i | ∃ h : i ∈ T, f ⟨i, h⟩ < n}
  have hTn_fin : ∀ n, (Tn n).Finite := by
    intro n
    refine Set.Finite.of_finite_image (f := fun i => if h : i ∈ T then f ⟨i, h⟩ else 0)
      ((Set.finite_Iio n).subset ?_) ?_
    · rintro _ ⟨i, ⟨h, hi⟩, rfl⟩
      simpa [h] using hi
    · rintro i ⟨hi, _⟩ j ⟨hj, _⟩ hij
      simp only [hi, hj, dite_true] at hij
      exact congrArg Subtype.val (hf hij)
  have hTn_mono : Monotone Tn := fun m n hmn i ⟨h, hi⟩ => ⟨h, lt_of_lt_of_le hi hmn⟩
  set Q := LinearMap.range ε with hQ
  have hmemQ : ∀ x, x ∈ Q ↔ ε x = x :=
    fun x => ⟨by rintro ⟨y, rfl⟩; exact hε y, fun h => ⟨x, h⟩⟩
  let Qn : ℕ → Submodule R M := fun n => Q ⊓ spanB b (Tn n)
  refine free_of_nat_chain Q Qn (fun m n h => inf_le_inf_left _ (spanB_mono b (hTn_mono h)))
    ?_ ?_ ?_
  · have : Tn 0 = ∅ := by ext i; simp [Tn]
    simp only [Qn, this, spanB, Set.image_empty, span_empty, inf_bot_eq]
  · apply le_antisymm (iSup_le fun n => inf_le_left)
    intro x hx
    have hxT := (mem_spanB b).mp (hrange hx)
    let n := ∑ i ∈ (b.repr x).support, (if h : i ∈ T then f ⟨i, h⟩ + 1 else 0)
    refine Submodule.mem_iSup_of_mem n ⟨hx, (mem_spanB b).mpr fun i hi => ?_⟩
    by_contra hne
    have hiT : i ∈ T := by
      by_contra h
      exact hne (hxT i h)
    apply hi ⟨hiT, ?_⟩
    have hsupp : i ∈ (b.repr x).support := Finsupp.mem_support_iff.mpr hne
    have := Finset.single_le_sum (f := fun i => if h : i ∈ T then f ⟨i, h⟩ + 1 else 0)
      (fun _ _ => Nat.zero_le _) hsupp
    simp only [hiT, dite_true] at this
    omega
  · intro n
    have hBfg : (Qn (n + 1)).FG := by
      set G := spanB b (Tn (n + 1)) with hG
      have : Module.Finite R G := Module.Finite.iff_fg.mpr (spanB_finite_fg b (hTn_fin _))
      let ψ : G →ₗ[R] M := (LinearMap.id - ε) ∘ₗ G.subtype
      have : Module.Free R (LinearMap.range ψ) :=
        free_of_fg_of_basis hfree b _ (Module.Finite.iff_fg.mp (Module.Finite.range ψ))
      have : Module.Projective R (LinearMap.range ψ) := Module.Projective.of_free
      obtain ⟨e, -⟩ := DartLean.semifir_split_ker ψ
      have : Module.Finite R (LinearMap.ker ψ) :=
        Module.Finite.of_surjective ((LinearMap.fst R _ _).comp e.toLinearMap)
          (Prod.fst_surjective.comp e.surjective)
      have hEq : Qn (n + 1) = (LinearMap.ker ψ).map G.subtype := by
        ext x
        constructor
        · rintro ⟨hxQ, hxG⟩
          refine ⟨⟨x, hxG⟩, ?_, rfl⟩
          simp [ψ, (hmemQ x).mp hxQ]
        · rintro ⟨y, hy, rfl⟩
          refine ⟨(hmemQ _).mpr ?_, y.property⟩
          have : (y : M) - ε y = 0 := hy
          exact (sub_eq_zero.mp this).symm
      rw [hEq]
      exact (Module.Finite.iff_fg.mp ‹_›).map _
    have : Module.Finite R (Qn (n + 1)) := Module.Finite.iff_fg.mpr hBfg
    have key : ∀ φ : Qn (n + 1) →ₗ[R] R, (∀ x, φ x = 0 ↔ (x : M) ∈ Qn n) →
        ∃ D : Submodule R M, Module.Free R D ∧ Disjoint (Qn n) D ∧ Qn n ⊔ D = Qn (n + 1) := by
      intro φ hφ
      have : Module.Free R (LinearMap.range φ) :=
        hfree _ (Module.Finite.iff_fg.mp (Module.Finite.range φ))
      have : Module.Projective R (LinearMap.range φ) := Module.Projective.of_free
      obtain ⟨D, ⟨eD⟩, hd, hs⟩ :=
        exists_compl_of_ker (inf_le_inf_left _ (spanB_mono b (hTn_mono n.le_succ))) φ hφ
      exact ⟨D, Module.Free.of_equiv eD.symm, hd, hs⟩
    by_cases ht : ∃ t : T, f t = n
    · obtain ⟨t, ht⟩ := ht
      refine key ((b.coord t) ∘ₗ (Qn (n + 1)).subtype) fun x => ?_
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply]
      constructor
      · intro h0
        refine ⟨x.property.1, (mem_spanB b).mpr fun i hi => ?_⟩
        by_cases hit : i = t
        · subst hit
          exact h0
        · by_contra hne
          obtain ⟨hiT, hlt⟩ : i ∈ Tn (n + 1) := by
            by_contra h
            exact hne ((mem_spanB b).mp x.property.2 i h)
          apply hi ⟨hiT, ?_⟩
          have : f ⟨i, hiT⟩ ≠ n := fun h => hit (congrArg Subtype.val (hf (h.trans ht.symm)))
          omega
      · intro hx
        refine (mem_spanB b).mp hx.2 t fun ⟨h, hlt⟩ => ?_
        have : f ⟨(t : ι), h⟩ = n := ht
        omega
    · push Not at ht
      refine key 0 fun x => ⟨fun _ => ⟨x.property.1, (mem_spanB b).mpr fun i hi => ?_⟩, fun _ => rfl⟩
      by_contra hne
      obtain ⟨hiT, hlt⟩ : i ∈ Tn (n + 1) := by
        by_contra h
        exact hne ((mem_spanB b).mp x.property.2 i h)
      exact hi ⟨hiT, by have := ht ⟨i, hiT⟩; omega⟩

/-! ## Kaplansky's argument: the general case -/

section General

variable {ι : Type*} (b : Module.Basis ι R M) (e : M →ₗ[R] M)

/-- A set `S` of basis indices is `e`-closed if `e` maps each `b i`, `i ∈ S`, into the span of
`b '' S`. -/
def IsClosed (S : Set ι) : Prop := ∀ i ∈ S, e (b i) ∈ spanB b S

variable {b e}

theorem IsClosed.map_mem {S : Set ι} (hS : IsClosed b e S) {m : M} (hm : m ∈ spanB b S) :
    e m ∈ spanB b S := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hS i hi
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact smul_mem _ a hx

theorem IsClosed.iUnion {κ : Sort*} {Sf : κ → Set ι} (h : ∀ k, IsClosed b e (Sf k)) :
    IsClosed b e (⋃ k, Sf k) := by
  intro i hi
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
  exact spanB_mono b (Set.subset_iUnion Sf k) (h k i hk)

theorem IsClosed.union {S S' : Set ι} (h : IsClosed b e S) (h' : IsClosed b e S') :
    IsClosed b e (S ∪ S') := by
  rw [Set.union_eq_iUnion]
  exact IsClosed.iUnion fun k => by cases k <;> assumption

/-- The slices `range e ⊓ span (b '' S)` over closed `S` turn unions into sups. -/
theorem inf_spanB_iUnion_le (he : ∀ m, e (e m) = e m) {κ : Sort*} (Sf : κ → Set ι)
    (hSf : ∀ k, IsClosed b e (Sf k)) :
    LinearMap.range e ⊓ spanB b (⋃ k, Sf k) ≤ ⨆ k, LinearMap.range e ⊓ spanB b (Sf k) := by
  rintro x ⟨⟨y, rfl⟩, hxS⟩
  rw [← he y, ← b.linearCombination_repr (e y), Finsupp.linearCombination_apply, map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun i hi => ?_
  rw [map_smul]
  refine smul_mem _ _ ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (b.mem_span_image.mp hxS (Finsupp.mem_support_iff.mpr hi))
  exact Submodule.mem_iSup_of_mem k ⟨⟨b i, rfl⟩, hSf k i hk⟩

variable (b e)

/-- The `n`-th stage of the countable `e`-closure of `{j}`. -/
noncomputable def closureSeq (j : ι) : ℕ → Set ι
  | 0 => {j}
  | k + 1 => closureSeq j k ∪ ⋃ i ∈ closureSeq j k, ↑(b.repr (e (b i))).support

/-- The countable `e`-closure of `{j}`. -/
noncomputable def closure (j : ι) : Set ι := ⋃ k, closureSeq b e j k

variable {b e}

theorem closureSeq_finite (j : ι) (k : ℕ) : (closureSeq b e j k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton j
  | succ k ih =>
    exact ih.union (ih.biUnion fun i _ => Finset.finite_toSet _)

theorem closure_countable (j : ι) : (closure b e j).Countable :=
  Set.countable_iUnion fun k => (closureSeq_finite j k).countable

theorem mem_closure_self (j : ι) : j ∈ closure b e j :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

theorem closure_isClosed (j : ι) : IsClosed b e (closure b e j) := by
  intro i hi
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
  rw [spanB, b.mem_span_image]
  intro l hl
  exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_biUnion hk hl)⟩

/-- **Kaplansky's argument, semifir case.** Over a ring whose f.g. left ideals are free, the
range of an idempotent endomorphism of a free module is free. -/
theorem free_range_of_idempotent (hfree : ∀ I : Ideal R, I.FG → Module.Free R I)
    (b : Module.Basis ι R M) (e : M →ₗ[R] M) (he : ∀ m, e (e m) = e m) :
    Module.Free R (LinearMap.range e) := by
  classical
  set Q := LinearMap.range e with hQ
  have hmemQ : ∀ x, x ∈ Q ↔ e x = x :=
    fun x => ⟨by rintro ⟨y, rfl⟩; exact he y, fun h => ⟨x, h⟩⟩
  refine free_of_extension Q {N | ∃ S, IsClosed b e S ∧ N = Q ⊓ spanB b S} ⟨∅, ?_, ?_⟩ ?_ ?_ ?_
  · intro i hi
    exact absurd hi (Set.notMem_empty i)
  · simp only [spanB, Set.image_empty, span_empty, inf_bot_eq]
  · intro c hc _ _
    choose S hS hNS using fun N (hN : N ∈ c) => hc hN
    let Sf : c → Set ι := fun N => S N.val N.property
    refine ⟨⋃ N, Sf N, IsClosed.iUnion fun N => hS N.val N.property, le_antisymm ?_ ?_⟩
    · refine sSup_le fun N hN => ?_
      rw [hNS N hN]
      exact inf_le_inf_left _ (spanB_mono b (Set.subset_iUnion Sf ⟨N, hN⟩))
    · refine (inf_spanB_iUnion_le he Sf fun N => hS N.val N.property).trans (iSup_le fun N => ?_)
      rw [← hNS N.val N.property]
      exact le_sSup N.property
  · rintro N ⟨S, -, rfl⟩
    exact inf_le_left
  · rintro N ⟨S, hS, rfl⟩ hN
    -- some countable closure is not already inside `N`
    obtain ⟨j, hj⟩ : ∃ j, ¬ Q ⊓ spanB b (closure b e j) ≤ Q ⊓ spanB b S := by
      by_contra h
      push Not at h
      apply hN
      refine le_antisymm inf_le_left fun x hx => ?_
      have hx' : x ∈ Q ⊓ spanB b (⋃ j, closure b e j) :=
        ⟨hx, (mem_spanB b).mpr fun i hi => absurd (Set.mem_iUnion.mpr ⟨i, mem_closure_self i⟩) hi⟩
      exact iSup_le h (inf_spanB_iUnion_le he _ closure_isClosed hx')
    set S' := S ∪ closure b e j with hS'
    have hS'c : IsClosed b e S' := hS.union (closure_isClosed j)
    set N' := Q ⊓ spanB b S' with hN'
    have hNN' : Q ⊓ spanB b S ≤ N' := inf_le_inf_left _ (spanB_mono b Set.subset_union_left)
    -- the quotient `N' / N`, as the coordinate projection away from `S`
    let φ : N' →ₗ[R] M := proj b Sᶜ ∘ₗ N'.subtype
    have hφ : ∀ x : N', φ x = 0 ↔ (x : M) ∈ Q ⊓ spanB b S := by
      intro x
      simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, proj_eq_zero_iff,
        compl_compl]
      exact ⟨fun h => ⟨x.property.1, h⟩, fun h => h.2⟩
    -- `proj Sᶜ ∘ e ∘ proj Sᶜ = proj Sᶜ ∘ e`, as `S` is closed
    have hkill : ∀ z, proj b Sᶜ (e (proj b Sᶜ z)) = proj b Sᶜ (e z) := by
      intro z
      have h1 : proj b Sᶜ z = z - proj b S z := eq_sub_of_add_eq' (proj_add_proj_compl b S z)
      have h2 : proj b Sᶜ (e (proj b S z)) = 0 :=
        proj_eq_zero b (by rw [compl_compl]; exact hS.map_mem (proj_mem b S z))
      rw [h1, map_sub, map_sub, h2, sub_zero]
    let ε : M →ₗ[R] M := proj b Sᶜ ∘ₗ e ∘ₗ proj b Sᶜ ∘ₗ proj b S'
    have hεS' : ∀ m, ε m ∈ spanB b (Sᶜ ∩ S') := by
      intro m
      exact proj_mem_inter b (hS'c.map_mem (spanB_mono b Set.inter_subset_right
        (proj_mem_inter b (proj_mem b S' m))))
    have hfix : ∀ y ∈ spanB b (Sᶜ ∩ S'), proj b S' y = y ∧ proj b Sᶜ y = y := fun y hy =>
      ⟨proj_eq_self b (spanB_mono b Set.inter_subset_right hy),
        proj_eq_self b (spanB_mono b Set.inter_subset_left hy)⟩
    have hεε : ∀ m, ε (ε m) = ε m := by
      intro m
      obtain ⟨h1, h2⟩ := hfix _ (hεS' m)
      change proj b Sᶜ (e (proj b Sᶜ (proj b S' (ε m)))) = ε m
      rw [h1, hkill]
      change proj b Sᶜ (e (proj b Sᶜ (e (proj b Sᶜ (proj b S' m))))) = ε m
      rw [hkill, he]
      rfl
    have hrange : LinearMap.range φ = LinearMap.range ε := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        refine ⟨φ x, ?_⟩
        have hx : φ x ∈ spanB b (Sᶜ ∩ S') := proj_mem_inter b x.property.2
        obtain ⟨h1, h2⟩ := hfix _ hx
        change proj b Sᶜ (e (proj b Sᶜ (proj b S' (φ x)))) = φ x
        rw [h1, h2]
        change proj b Sᶜ (e (proj b Sᶜ (x : M))) = proj b Sᶜ (x : M)
        rw [hkill, (hmemQ _).mp x.property.1]
      · rintro _ ⟨m, rfl⟩
        have hw : e (proj b Sᶜ (proj b S' m)) ∈ N' :=
          ⟨⟨_, rfl⟩, hS'c.map_mem (spanB_mono b Set.inter_subset_right
            (proj_mem_inter b (proj_mem b S' m)))⟩
        exact ⟨⟨_, hw⟩, rfl⟩
    have hcount : (Sᶜ ∩ S').Countable := (closure_countable j).mono fun i ⟨hi, hi'⟩ =>
      hi'.resolve_left hi
    have : Module.Free R (LinearMap.range ε) :=
      free_range_of_countable hfree b ε hεε (Sᶜ ∩ S') hcount fun _ ⟨m, hm⟩ => hm ▸ hεS' m
    have : Module.Free R (LinearMap.range φ) :=
      Module.Free.of_equiv (LinearEquiv.ofEq _ _ hrange.symm)
    have : Module.Projective R (LinearMap.range φ) := Module.Projective.of_free
    obtain ⟨D, ⟨eD⟩, hd, hs⟩ := exists_compl_of_ker hNN' φ hφ
    refine ⟨D, Module.Free.of_equiv eD.symm, hd, hs ▸ ⟨S', hS'c, rfl⟩, fun hD => hj ?_⟩
    have : N' ≤ Q ⊓ spanB b S := hs ▸ sup_le le_rfl hD
    exact (inf_le_inf_left _ (spanB_mono b Set.subset_union_right)).trans this

end General

/-- **Over a semifir every projective module is free** (Cohn, *Free Ideal Rings and
Localization in General Rings*, Theorem 2.3.2 / Kaplansky + Albrecht). Only freeness of f.g.
left ideals is used, not IBN. -/
theorem free_of_projective_of_fg_free (hfree : ∀ I : Ideal R, I.FG → Module.Free R I)
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Projective R P] : Module.Free R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R P)
  have hs' : ∀ p, Finsupp.linearCombination R id (s p) = p := fun p => LinearMap.congr_fun hs p
  let e : (P →₀ R) →ₗ[R] (P →₀ R) := s ∘ₗ Finsupp.linearCombination R id
  have he : ∀ m, e (e m) = e m := fun m => by simp only [e, LinearMap.comp_apply, hs']
  have hfr := free_range_of_idempotent hfree (Finsupp.basisSingleOne) e he
  have hsinj : Function.Injective s := fun a b h => by rw [← hs' a, ← hs' b, h]
  have hrange : LinearMap.range s = LinearMap.range e := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      exact ⟨s p, by simp only [e, LinearMap.comp_apply, hs']⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨_, rfl⟩
  exact Module.Free.of_equiv
    ((LinearEquiv.ofInjective s hsinj).trans (LinearEquiv.ofEq _ _ hrange)).symm

end DartLean.SemifirProjectiveFree
