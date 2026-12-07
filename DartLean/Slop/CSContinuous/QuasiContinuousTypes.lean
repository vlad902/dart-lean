module

public import DartLean.Slop.CSContinuous.QuasiContinuousIC

@[expose] public section

universe u

namespace DartLean

/-!
# Mohamed–Müller Lemma 3.14 without direct finiteness

Mohamed–Müller, *Continuous and Discrete Modules* (LMS Lecture Notes 147, 1990), Lemma 3.14: a
quasi-continuous module `M` is continuous as soon as every monomorphism `M → M` with essential
image is onto.  Their proof runs through Corollary 2.32 (isomorphic submodules have isomorphic
closures), i.e. through the directly-finite / purely-infinite type decomposition (Thm 1.35,
2.29, 2.31).  Here the type decomposition is replaced by the square-free / quasi-injective
decomposition of Mohamed–Müller §2.5 (proofs of Prop. 2.35 and Thm 2.37), which only needs two
Zorn arguments over partial isomorphisms:

* `exists_decomposition` — a quasi-continuous `M` is `D ⊕ P` with `D` **square free** (no two
  disjoint nonzero isomorphic submodules), `P` **quasi-injective**, and `D`, `P` **orthogonal**
  (no nonzero isomorphic submodules).  First a maximal pair `K₁ ≅ K₂` of disjoint submodules has
  closures `N₁ ≅ N₂` with square-free complement `F`; then a maximal partial monomorphism
  `F ⊇ H → N₁` makes `H` a summand, and `D` is a complement of `H` in `F`, `P = H ⊕ N₁ ⊕ N₂`.
* `eq_of_equiv_of_isEssentialIn` — given such a decomposition and the hypothesis on essential
  monomorphisms, `T ≅ I ≤ₑ S` (with `T`, `S` summands) forces `I = S`.  Every summand splits
  into a part disjoint from `P` and a part disjoint from `D`; the first is moved into `D` by the
  projection and handled by the directly-finite cancellation `QuasiContIC.nonempty_equiv_compl_of_essential`
  (`D` is directly finite, being square free), the second by quasi-injectivity of `P`.
* `isC2_of_forall_injective` — hence (C2).

No centrality of the decomposition is used: orthogonal summands of a quasi-continuous module can
have nonzero homomorphisms between them (`ℚ ⊕ ℤ(p^∞)` over `ℤ`).
-/

namespace QCTypes

open QuasiContIC InternalCancellation

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

section Basic

/-- A summand essential in a larger submodule is that submodule. -/
theorem eq_of_isSummand_of_isEssentialIn {S T : Submodule R M} (hS : IsSummand S)
    (h : IsEssentialIn S T) : S = T := by
  obtain ⟨S', hS'⟩ := hS
  have hT : T = S ⊔ T ⊓ S' := by
    rw [inf_comm, ← sup_inf_assoc_of_le S' h.le, hS'.sup_eq_top, top_inf_eq]
  have h0 : T ⊓ S' = ⊥ := by
    by_contra hne
    exact h.2 _ inf_le_left hne (le_bot_iff.mp ((inf_le_inf_left S inf_le_right).trans
      hS'.disjoint.le_bot))
  rw [hT, h0, sup_bot_eq]

/-- Essentiality is carried along a linear map that is injective on the larger submodule. -/
theorem isEssentialIn_map_of_injOn {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {X Z : Submodule R M} (hf : Set.InjOn f Z) (h : IsEssentialIn X Z) :
    IsEssentialIn (X.map f) (Z.map f) := by
  refine ⟨Submodule.map_mono h.le, fun K hK hK0 hcon => ?_⟩
  obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨z, hz, rfl⟩ := hK hyK
  have hK' : Z ⊓ K.comap f ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨z, ⟨hz, hyK⟩, fun h0 => hy0 (by rw [h0, map_zero])⟩
  obtain ⟨x, ⟨hxX, hxZ, hxK⟩, hx0⟩ :=
    (Submodule.ne_bot_iff _).mp (h.2 _ inf_le_left hK')
  have hfx : f x ∈ X.map f ⊓ K := ⟨Submodule.mem_map_of_mem hxX, hxK⟩
  rw [hcon, Submodule.mem_bot] at hfx
  exact hx0 (hf hxZ (Submodule.zero_mem _) (by rw [hfx, map_zero]))

/-- The projection onto `F` along `P` is injective on anything disjoint from `P`. -/
theorem injOn_projection {F P Z : Submodule R M} (h : IsCompl F P) (hZ : Disjoint Z P) :
    Set.InjOn (F.projection P h) Z := by
  intro x hx y hy hxy
  have hm : x - y ∈ P := by
    rw [← Submodule.projection_apply_eq_zero_iff h, map_sub, hxy, sub_self]
  have := hZ.le_bot ⟨Z.sub_mem hx hy, hm⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp this)

/-- The projection onto `F` along `P` fixes everything already in `F`. -/
theorem map_projection_of_le {F P X : Submodule R M} (h : IsCompl F P) (hX : X ≤ F) :
    X.map (F.projection P h) = X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Submodule.projection_apply_of_mem_left h (hX hy)]; exact hy
  · intro hx
    exact ⟨x, hx, Submodule.projection_apply_of_mem_left h (hX hx)⟩

theorem map_projection_le {F P X : Submodule R M} (h : IsCompl F P) :
    X.map (F.projection P h) ≤ F := by
  rintro _ ⟨y, -, rfl⟩
  exact Submodule.projection_apply_mem h y

/-- **Projecting a summand.**  If `M = F ⊕ P` and the summand `Z` misses `P`, its projection
onto `F` along `P` is again a summand. -/
theorem isSummand_map_projection (hQC : IsQC R M) {F P Z : Submodule R M} (h : IsCompl F P)
    (hZ : IsSummand Z) (hZP : Disjoint Z P) : IsSummand (Z.map (F.projection P h)) := by
  have hP : IsSummand P := ⟨F, h.symm⟩
  obtain ⟨Q, hQ⟩ := hQC.c3 Z P hZ hP hZP
  set Z' := Z.map (F.projection P h)
  have hsup : Z' ⊔ P = Z ⊔ P := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨z, hz, rfl⟩
      have : F.projection P h z = z - (z - F.projection P h z) := by abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_left hz)
        (Submodule.mem_sup_right (Submodule.sub_projection_mem h z))
    · refine sup_le (fun z hz => ?_) le_sup_right
      have : z = F.projection P h z + (z - F.projection P h z) := by abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left ⟨z, hz, rfl⟩)
        (Submodule.mem_sup_right (Submodule.sub_projection_mem h z))
  have hZ'P : Disjoint Z' P := h.disjoint.mono_left (map_projection_le h)
  refine ⟨P ⊔ Q, hZ'P.disjoint_sup_right_of_disjoint_sup_left (hsup ▸ hQ.disjoint), ?_⟩
  rw [codisjoint_iff, ← sup_assoc, hsup]
  exact hQ.sup_eq_top

/-- **Closures inside a summand.**  In a quasi-continuous module every submodule of a summand `S`
is essential in a summand contained in `S`. -/
theorem exists_closure_le (hQC : IsQC R M) {S X : Submodule R M} (hS : IsSummand S)
    (hX : X ≤ S) : ∃ C, IsSummand C ∧ IsEssentialIn X C ∧ C ≤ S := by
  obtain ⟨S', hS'⟩ := hS
  obtain ⟨Z, hZ, hXZ⟩ := hQC.c1 X
  have hZS' : Disjoint Z S' :=
    disjoint_of_isEssentialIn hXZ (isEssentialIn_self S') (hS'.disjoint.mono_left hX)
  refine ⟨Z.map (S.projection S' hS'), isSummand_map_projection hQC hS' hZ hZS', ?_,
    map_projection_le hS'⟩
  have := isEssentialIn_map_of_injOn _ (injOn_projection hS' hZS') hXZ
  rwa [map_projection_of_le hS' hX] at this

end Basic

section RelInj

/-- Relative injectivity pulls back along a monomorphism of the domain. -/
theorem RelInj.of_injective {A A' B : Submodule R M} (hAB : RelInj A B) (j : A' →ₗ[R] A)
    (hj : Function.Injective j) : RelInj A' B := by
  intro X hX f
  let jM : A' →ₗ[R] M := A.subtype ∘ₗ j
  have hjM : Function.Injective jM := A.injective_subtype.comp hj
  let X₁ : Submodule R M := (X.comap A'.subtype).map jM
  have hX₁ : X₁ ≤ A := by rintro _ ⟨y, -, rfl⟩; exact (j y).property
  let κ : X →ₗ[R] X₁ := LinearMap.codRestrict X₁ (jM ∘ₗ Submodule.inclusion hX)
    (fun x => ⟨Submodule.inclusion hX x, x.property, rfl⟩)
  have hκi : Function.Injective κ := fun x y hxy => by
    have h0 : ((κ x : X₁) : M) = ((κ y : X₁) : M) := by rw [hxy]
    have h1 : j (Submodule.inclusion hX x) = j (Submodule.inclusion hX y) := Subtype.ext h0
    have h2 := hj h1
    have h3 : ((Submodule.inclusion hX x : A') : M) = (Submodule.inclusion hX y : A') :=
      congrArg Subtype.val h2
    exact Subtype.ext h3
  have hκs : Function.Surjective κ := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩
  let κe := LinearEquiv.ofBijective κ ⟨hκi, hκs⟩
  obtain ⟨g₁, hg₁⟩ := hAB X₁ hX₁ (f ∘ₗ κe.symm.toLinearMap)
  refine ⟨g₁ ∘ₗ j, fun x => ?_⟩
  have hx : Submodule.inclusion hX₁ (κ x) = j (Submodule.inclusion hX x) := Subtype.ext rfl
  have := hg₁ (κ x)
  rw [hx] at this
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at this ⊢
  rw [this]
  have : κe.symm (κ x) = x := κe.symm_apply_apply x
  rw [this]

/-- Relative injectivity is invariant under isomorphism of the codomain. -/
theorem RelInj.of_equiv_right {A B B' : Submodule R M} (hAB : RelInj A B) (e : B ≃ₗ[R] B') :
    RelInj A B' := by
  intro X hX f
  obtain ⟨g, hg⟩ := hAB X hX (e.symm.toLinearMap ∘ₗ f)
  refine ⟨e.toLinearMap ∘ₗ g, fun x => ?_⟩
  simp [hg x]

/-- **Mohamed–Müller 1.17**: a summand of `P` that is contained in `P` receives all maps from
submodules of `P` when `P` is quasi-injective. -/
theorem RelInj.of_le_of_isSummand {P C T : Submodule R M} (hP : RelInj P P) (hC : C ≤ P)
    (hT : IsSummand T) (hTP : T ≤ P) : RelInj C T := by
  obtain ⟨Q, hQ⟩ := hT
  intro X hX f
  obtain ⟨g, hg⟩ := hP X (hX.trans hC) (Submodule.inclusion hTP ∘ₗ f)
  refine ⟨T.projectionOnto Q hQ ∘ₗ P.subtype ∘ₗ g ∘ₗ Submodule.inclusion hC, fun x => ?_⟩
  have h1 : Submodule.inclusion hC (Submodule.inclusion hX x) =
      Submodule.inclusion (hX.trans hC) x := rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, h1, hg x]
  exact Submodule.projectionOnto_apply_left hQ (f x)

/-- The internal direct sum of disjoint submodules, with its explicit addition map. -/
noncomputable def sumEquiv {A B : Submodule R M} (h : Disjoint A B) : (A × B) ≃ₗ[R] ↥(A ⊔ B) :=
  (LinearEquiv.ofInjective (A.subtype.coprod B.subtype) (LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype, Submodule.ker_subtype,
      Submodule.prod_bot]
    rwa [Submodule.range_subtype, Submodule.range_subtype]))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]))

theorem coe_sumEquiv {A B : Submodule R M} (h : Disjoint A B) (x : A × B) :
    ((sumEquiv h x : ↥(A ⊔ B)) : M) = x.1 + x.2 := rfl

theorem coe_sumEquiv_symm {A B : Submodule R M} (h : Disjoint A B) (x : ↥(A ⊔ B)) :
    (((sumEquiv h).symm x).1 : M) + ((sumEquiv h).symm x).2 = x := by
  rw [← coe_sumEquiv h, LinearEquiv.apply_symm_apply]

/-- **Mohamed–Müller 1.6** (two summands): `B₁ ⊕ B₂` is `A`-injective when both are. -/
theorem RelInj.sup_right {A B₁ B₂ : Submodule R M} (h₁ : RelInj A B₁) (h₂ : RelInj A B₂)
    (hB : Disjoint B₁ B₂) : RelInj A (B₁ ⊔ B₂) := by
  intro X hX f
  let σ := sumEquiv hB
  obtain ⟨g₁, hg₁⟩ := h₁ X hX (LinearMap.fst R B₁ B₂ ∘ₗ σ.symm.toLinearMap ∘ₗ f)
  obtain ⟨g₂, hg₂⟩ := h₂ X hX (LinearMap.snd R B₁ B₂ ∘ₗ σ.symm.toLinearMap ∘ₗ f)
  refine ⟨σ.toLinearMap ∘ₗ g₁.prod g₂, fun x => ?_⟩
  have e : (g₁.prod g₂) (Submodule.inclusion hX x) = σ.symm (f x) := by
    exact Prod.ext (hg₁ x) (hg₂ x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, e,
    LinearEquiv.apply_symm_apply]

/-- **Mohamed–Müller 1.5** (two summands): `B` is `A₁ ⊕ A₂`-injective when it is `A₁`- and
`A₂`-injective. -/
theorem RelInj.sup_left {A₁ A₂ B : Submodule R M} (h₁ : RelInj A₁ B) (h₂ : RelInj A₂ B)
    (hA : Disjoint A₁ A₂) : RelInj (A₁ ⊔ A₂) B := by
  intro X hX f
  let σ := sumEquiv hA
  let π₁ : ↥(A₁ ⊔ A₂) →ₗ[R] A₁ := LinearMap.fst R A₁ A₂ ∘ₗ σ.symm.toLinearMap
  let π₂ : ↥(A₁ ⊔ A₂) →ₗ[R] A₂ := LinearMap.snd R A₁ A₂ ∘ₗ σ.symm.toLinearMap
  have hπ : ∀ a, ((π₁ a : A₁) : M) + (π₂ a : A₂) = a := fun a => coe_sumEquiv_symm hA a
  -- extend `f` on `X ⊓ A₁`
  have hX₁ : X ⊓ A₁ ≤ A₁ := inf_le_right
  obtain ⟨g₁, hg₁⟩ := h₁ _ hX₁ (f ∘ₗ Submodule.inclusion inf_le_left)
  -- the correction `f' = f - g₁ ∘ π₁` factors through `π₂`
  let f' : X →ₗ[R] B := f - g₁ ∘ₗ π₁ ∘ₗ Submodule.inclusion hX
  let q : X →ₗ[R] A₂ := π₂ ∘ₗ Submodule.inclusion hX
  let Y : Submodule R M := (LinearMap.range q).map A₂.subtype
  have hY : Y ≤ A₂ := by rintro _ ⟨y, -, rfl⟩; exact y.property
  let q' : X →ₗ[R] Y := LinearMap.codRestrict Y (A₂.subtype ∘ₗ q)
    (fun x => ⟨q x, ⟨x, rfl⟩, rfl⟩)
  have hq' : Function.Surjective q' := by
    rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker q' ≤ LinearMap.ker f' := by
    intro x hx
    have hq0 : ((π₂ (Submodule.inclusion hX x) : A₂) : M) = 0 := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxA : (x : M) ∈ A₁ := by
      have := hπ (Submodule.inclusion hX x)
      rw [hq0, add_zero] at this
      change _ = (x : M) at this
      rw [← this]; exact (π₁ _).property
    have hπ₁ : π₁ (Submodule.inclusion hX x) = ⟨x, hxA⟩ := by
      apply Subtype.ext
      have := hπ (Submodule.inclusion hX x)
      rw [hq0, add_zero] at this
      exact this
    have := hg₁ ⟨x, x.property, hxA⟩
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    have e1 : Submodule.inclusion hX₁ ⟨x, x.property, hxA⟩ = ⟨x, hxA⟩ := rfl
    have e2 : Submodule.inclusion (inf_le_left : X ⊓ A₁ ≤ X) ⟨x, x.property, hxA⟩ = x := rfl
    rw [e1, e2] at this
    simp only [LinearMap.mem_ker, f', LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, hπ₁, this, sub_self]
  let h : Y →ₗ[R] B := (LinearMap.ker q').liftQ f' hker ∘ₗ
    (q'.quotKerEquivOfSurjective hq').symm.toLinearMap
  have hh : ∀ x, h (q' x) = f' x := fun x => by
    simp [h, LinearMap.quotKerEquivOfSurjective_symm_apply]
  obtain ⟨g₂, hg₂⟩ := h₂ Y hY h
  refine ⟨g₁ ∘ₗ π₁ + g₂ ∘ₗ π₂, fun x => ?_⟩
  have e3 : Submodule.inclusion hY (q' x) = π₂ (Submodule.inclusion hX x) := Subtype.ext rfl
  have := hg₂ (q' x)
  rw [e3, hh] at this
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, this, f',
    LinearMap.sub_apply]
  abel

end RelInj

section Graph

variable {B₁ B₂ : Submodule R M} {G : Submodule R (M × M)}

theorem dom_graphOf {X Y : Submodule R M} (σ : X ≃ₗ[R] Y) : dom (graphOf σ) = X := by
  ext x
  rw [mem_dom]
  constructor
  · rintro ⟨y, hy⟩; exact ((mem_graphOf σ).mp hy).1
  · intro hx; exact ⟨σ ⟨x, hx⟩, (mem_graphOf σ).mpr ⟨hx, rfl⟩⟩

theorem cod_graphOf {X Y : Submodule R M} (σ : X ≃ₗ[R] Y) : cod (graphOf σ) = Y := by
  ext y
  rw [mem_cod]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, hxy⟩ := (mem_graphOf σ).mp hx
    have := (σ ⟨x, h⟩).property
    rwa [hxy] at this
  · intro hy
    refine ⟨σ.symm ⟨y, hy⟩, (mem_graphOf σ).mpr ⟨(σ.symm ⟨y, hy⟩).property, ?_⟩⟩
    simp

theorem dom_sup (G G' : Submodule R (M × M)) : dom (G ⊔ G') = dom G ⊔ dom G' :=
  Submodule.map_sup _ _ _

theorem cod_sup (G G' : Submodule R (M × M)) : cod (G ⊔ G') = cod G ⊔ cod G' :=
  Submodule.map_sup _ _ _

theorem dom_mono {G G' : Submodule R (M × M)} (h : G ≤ G') : dom G ≤ dom G' :=
  Submodule.map_mono h

/-- Adjoining the graph of an isomorphism between pieces disjoint from the domain and codomain
keeps a partial isomorphism. -/
theorem IsPartialIso.sup_graphOf (hG : IsPartialIso B₁ B₂ G) {X Y : Submodule R M}
    (σ : X ≃ₗ[R] Y) (hX : X ≤ B₁) (hY : Y ≤ B₂) (hdX : Disjoint (dom G) X)
    (hdY : Disjoint (cod G) Y) : IsPartialIso B₁ B₂ (G ⊔ graphOf σ) := by
  have split : ∀ z ∈ G ⊔ graphOf σ, ∃ a ∈ G, ∃ h : z.1 - a.1 ∈ X,
      z.2 - a.2 = (σ ⟨z.1 - a.1, h⟩ : M) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨hbX, hbY⟩ := (mem_graphOf σ).mp hb
    refine ⟨a, ha, by simpa using hbX, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    exact hbY.symm
  refine ⟨sup_le hG.le_prod (graphOf_le_prod σ hX hY), fun z hz h1 => ?_, fun z hz h2 => ?_⟩
  · obtain ⟨a, ha, hx, hy⟩ := split z hz
    have ha1 : a.1 = 0 := by
      have hm : a.1 ∈ dom G ⊓ X := ⟨mem_dom.mpr ⟨a.2, ha⟩, by
        have : a.1 = -(z.1 - a.1) := by rw [h1]; abel
        rw [this]; exact X.neg_mem hx⟩
      simpa using hdX.le_bot hm
    have ha2 : a.2 = 0 := hG.fst a ha ha1
    have hsub : (⟨z.1 - a.1, hx⟩ : X) = 0 := Subtype.ext (by simp [h1, ha1])
    rw [hsub, map_zero] at hy
    have : z.2 = a.2 := by simpa [sub_eq_zero] using hy
    rw [this, ha2]
  · obtain ⟨a, ha, hx, hy⟩ := split z hz
    have ha2 : a.2 = 0 := by
      have hm : a.2 ∈ cod G ⊓ Y := ⟨mem_cod.mpr ⟨a.1, ha⟩, by
        have : a.2 = -(z.2 - a.2) := by rw [h2]; abel
        rw [this, hy]; exact Y.neg_mem (σ _).property⟩
      simpa using hdY.le_bot hm
    have ha1 : a.1 = 0 := hG.snd a ha ha2
    have h0 : σ ⟨z.1 - a.1, hx⟩ = 0 := Subtype.ext (by rw [← hy, h2, ha2, sub_zero]; rfl)
    have := congrArg Subtype.val (σ.injective (h0.trans (map_zero σ).symm))
    simp only [ZeroMemClass.coe_zero, ha1, sub_zero] at this
    exact this

/-- Zorn: a maximal partial isomorphism of `M` whose domain and codomain are disjoint. -/
theorem exists_maximal_disjoint_isPartialIso :
    ∃ G : Submodule R (M × M),
      Maximal (fun G' => IsPartialIso ⊤ ⊤ G' ∧ Disjoint (dom G') (cod G')) G := by
  have hbot : IsPartialIso (⊤ : Submodule R M) ⊤ (⊥ : Submodule R (M × M)) ∧
      Disjoint (dom (⊥ : Submodule R (M × M))) (cod ⊥) := by
    refine ⟨⟨bot_le, ?_, ?_⟩, ?_⟩
    · intro z hz _; simp only [Submodule.mem_bot] at hz; simp [hz]
    · intro z hz _; simp only [Submodule.mem_bot] at hz; simp [hz]
    · simp [dom, Submodule.map_bot]
  obtain ⟨G, -, hmax⟩ :
      ∃ G, (⊥ : Submodule R (M × M)) ≤ G ∧ Maximal (· ∈ {G' : Submodule R (M × M) |
        IsPartialIso ⊤ ⊤ G' ∧ Disjoint (dom G') (cod G')}) G := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) ⊥ hbot
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    have hmem : ∀ z ∈ sSup ch, ∃ J ∈ ch, z ∈ J := fun z hz =>
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hz
    refine ⟨⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).1.le_prod hzJ
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).1.fst z hzJ
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).1.snd z hzJ
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      obtain ⟨b, hb⟩ := mem_dom.mp hx1
      obtain ⟨a, ha⟩ := mem_cod.mp hx2
      obtain ⟨J₁, hJ₁, h1⟩ := hmem _ hb
      obtain ⟨J₂, hJ₂, h2⟩ := hmem _ ha
      obtain ⟨J, hJ, hJ₁J, hJ₂J⟩ := hchain.directedOn J₁ hJ₁ J₂ hJ₂
      exact (Submodule.disjoint_def.mp (hchsub hJ).2) x (mem_dom.mpr ⟨b, hJ₁J h1⟩)
        (mem_cod.mpr ⟨a, hJ₂J h2⟩)
  exact ⟨G, hmax⟩

end Graph

section Decomposition

/-- `F` is **square free**: it contains no two disjoint nonzero isomorphic submodules. -/
def SqFree (F : Submodule R M) : Prop :=
  ∀ X Y : Submodule R M, X ≤ F → Y ≤ F → Disjoint X Y → Nonempty (X ≃ₗ[R] Y) → X = ⊥

theorem SqFree.mono {F F' : Submodule R M} (h : SqFree F) (hle : F' ≤ F) : SqFree F' :=
  fun X Y hX hY => h X Y (hX.trans hle) (hY.trans hle)

/-- **Mohamed–Müller 1.31** for two summands: a nonzero submodule of `A ⊕ B` has a nonzero
submodule isomorphic to a submodule of `A` or of `B`. -/
theorem exists_equiv_of_le_sup {A B Y : Submodule R M} (hAB : Disjoint A B) (hY : Y ≤ A ⊔ B)
    (hY0 : Y ≠ ⊥) : ∃ Y' ≤ Y, Y' ≠ ⊥ ∧ ∃ Z, (Z ≤ A ∨ Z ≤ B) ∧ Nonempty (Y' ≃ₗ[R] Z) := by
  by_cases hYB : Y ⊓ B = ⊥
  · let σ := sumEquiv hAB
    let π : Y →ₗ[R] M := A.subtype ∘ₗ LinearMap.fst R A B ∘ₗ σ.symm.toLinearMap ∘ₗ
      Submodule.inclusion hY
    have hπ : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      have h0 : ((σ.symm (Submodule.inclusion hY y)).1 : M) = 0 := hy
      have hsum := coe_sumEquiv_symm hAB (Submodule.inclusion hY y)
      rw [h0, zero_add] at hsum
      have hyB : (y : M) ∈ Y ⊓ B := ⟨y.property, hsum ▸ (σ.symm _).2.property⟩
      rw [hYB, Submodule.mem_bot] at hyB
      exact (Submodule.mem_bot R).mpr (Subtype.ext hyB)
    refine ⟨Y, le_rfl, hY0, LinearMap.range π, Or.inl ?_, ⟨LinearEquiv.ofInjective π hπ⟩⟩
    rintro _ ⟨y, rfl⟩
    exact (σ.symm _).1.property
  · exact ⟨Y ⊓ B, inf_le_left, hYB, Y ⊓ B, Or.inr inf_le_right, ⟨LinearEquiv.refl R _⟩⟩

theorem ne_bot_of_equiv {U V : Submodule R M} (e : U ≃ₗ[R] V) (hU : U ≠ ⊥) : V ≠ ⊥ :=
  fun hV => hU (eq_bot_of_equiv_bot e hV)

variable (R M) in
/-- The square-free / quasi-injective decomposition `M = D ⊕ P`. -/
structure Decomp (D P : Submodule R M) : Prop where
  compl : IsCompl D P
  sqFree : SqFree D
  orth : Orth D P
  qi : RelInj P P

/-- **Mohamed–Müller 2.35/2.37 (existence)**: a quasi-continuous module is the direct sum of a
square-free submodule and an orthogonal quasi-injective one. -/
theorem exists_decomp (hQC : IsQC R M) : ∃ D P : Submodule R M, Decomp R M D P := by
  -- a maximal pair `K₁ ≅ K₂` of disjoint submodules, and its closures `N₁ ≅ N₂`
  obtain ⟨G, hG⟩ := exists_maximal_disjoint_isPartialIso (R := R) (M := M)
  set K₁ := dom G
  set K₂ := cod G
  obtain ⟨N₁, hN₁s, hK₁⟩ := hQC.c1 K₁
  obtain ⟨N₂, hN₂s, hK₂⟩ := hQC.c1 K₂
  have hN : Disjoint N₁ N₂ := disjoint_of_isEssentialIn hK₁ hK₂ hG.1.2
  obtain ⟨F, hF⟩ := hQC.c3 N₁ N₂ hN₁s hN₂s hN
  obtain ⟨ν⟩ := nonempty_equiv_of_essential hQC hN₁s hN₂s hN hK₁ hK₂ hG.1.1.equiv
  have hFN₁ : Disjoint F N₁ := hF.symm.disjoint.mono_right le_sup_left
  have hFN₂ : Disjoint F N₂ := hF.symm.disjoint.mono_right le_sup_right
  -- the complement `F` is square free
  have hFsq : SqFree F := by
    intro X Y hXF hYF hXY ⟨σ⟩
    have hdX : Disjoint (dom G) X := (hFN₁.mono hXF hK₁.le).symm
    have hdY : Disjoint (cod G) Y := (hFN₂.mono hYF hK₂.le).symm
    have hP := IsPartialIso.sup_graphOf hG.1.1 σ le_top le_top hdX hdY
    have hD : Disjoint (dom (G ⊔ graphOf σ)) (cod (G ⊔ graphOf σ)) := by
      rw [dom_sup, cod_sup, dom_graphOf, cod_graphOf, Submodule.disjoint_def]
      intro v hv1 hv2
      obtain ⟨k₁, hk₁, x, hx, rfl⟩ := Submodule.mem_sup.mp hv1
      obtain ⟨k₂, hk₂, y, hy, hv⟩ := Submodule.mem_sup.mp hv2
      have hkd : k₁ - k₂ = y - x := by rw [sub_eq_sub_iff_add_eq_add, ← hv, add_comm]
      have hk0 : k₁ - k₂ = 0 := by
        have hm : k₁ - k₂ ∈ (N₁ ⊔ N₂) ⊓ F :=
          ⟨sub_mem (Submodule.mem_sup_left (hK₁.le hk₁)) (Submodule.mem_sup_right (hK₂.le hk₂)),
            hkd ▸ sub_mem (hYF hy) (hXF hx)⟩
        simpa using hF.disjoint.le_bot hm
      have hk : k₁ = 0 := by
        have hm : k₁ ∈ K₁ ⊓ K₂ := ⟨hk₁, (sub_eq_zero.mp hk0) ▸ hk₂⟩
        simpa using hG.1.2.le_bot hm
      have hxy : x = 0 := by
        have hm : x ∈ X ⊓ Y := ⟨hx, by
          have : y = x := by rw [← sub_eq_zero, ← hkd, hk0]
          exact this ▸ hy⟩
        simpa using hXY.le_bot hm
      rw [hk, hxy, add_zero]
    have hle := hG.2 ⟨hP, hD⟩ le_sup_left
    have hX : X ≤ K₁ := by
      have := dom_mono (le_sup_right.trans hle : graphOf σ ≤ G)
      rwa [dom_graphOf] at this
    exact le_bot_iff.mp ((le_inf hX hXF).trans (hFN₁.mono_right hK₁.le).symm.le_bot)
  -- a maximal partial isomorphism `H ≅ H₁` from `F` into `N₁`
  obtain ⟨G₂, hG₂⟩ := exists_maximal_isPartialIso F N₁
  set H := dom G₂
  set H₁ := cod G₂
  have hHF : H ≤ F := hG₂.1.dom_le
  have hH₁N₁ : H₁ ≤ N₁ := hG₂.1.cod_le
  let θ : H ≃ₗ[R] H₁ := hG₂.1.equiv
  -- nothing disjoint from `H` embeds into `N₁` away from `H₁`
  have noEmb : ∀ X Z : Submodule R M, X ≤ F → Disjoint H X → Z ≤ N₁ → Disjoint H₁ Z →
      Nonempty (X ≃ₗ[R] Z) → X = ⊥ := by
    rintro X Z hXF hHX hZN hH₁Z ⟨σ⟩
    have hP := IsPartialIso.sup_graphOf hG₂.1 σ hXF hZN hHX hH₁Z
    have hle := hG₂.2 hP le_sup_left
    have hX : X ≤ H := by
      have := dom_mono (le_sup_right.trans hle : graphOf σ ≤ G₂)
      rwa [dom_graphOf] at this
    exact le_bot_iff.mp ((le_inf hX le_rfl).trans hHX.le_bot)
  -- `H` is a summand
  have hHs : IsSummand H := by
    obtain ⟨ψ, hψ⟩ := relInj_of_isSummand hQC hN₁s hFN₁ H hHF
      (Submodule.inclusion hH₁N₁ ∘ₗ θ.toLinearMap)
    obtain ⟨C, hCs, hHC⟩ := hQC.c1 H
    have hCN : Disjoint C (N₁ ⊔ N₂) :=
      disjoint_of_isEssentialIn hHC (isEssentialIn_self _) (hF.symm.disjoint.mono_left hHF)
    set p := F.projection (N₁ ⊔ N₂) hF.symm
    set C' := C.map p
    have hC's : IsSummand C' := isSummand_map_projection hQC hF.symm hCs hCN
    have hC'F : C' ≤ F := map_projection_le hF.symm
    have hHC' : IsEssentialIn H C' := by
      have := isEssentialIn_map_of_injOn p (injOn_projection hF.symm hCN) hHC
      rwa [map_projection_of_le hF.symm hHF] at this
    -- `ψ` is injective on `C'`
    have hψH : ∀ x : F, (x : M) ∈ H → ψ x = 0 → (x : M) = 0 := by
      intro x hx h0
      have := hψ ⟨x, hx⟩
      have e : Submodule.inclusion hHF ⟨x, hx⟩ = x := rfl
      rw [e, h0] at this
      have h1 : θ ⟨x, hx⟩ = 0 := by
        apply Subtype.ext
        have := congrArg Subtype.val this
        simpa using this.symm
      have := congrArg Subtype.val (θ.injective (h1.trans (map_zero θ).symm))
      simpa using this
    have hψC' : ∀ x : F, (x : M) ∈ C' → ψ x = 0 → (x : M) = 0 := by
      intro x hx h0
      by_contra hne
      have hK : (Submodule.span R {(x : M)}) ≠ ⊥ := by
        simpa [Submodule.span_singleton_eq_bot] using hne
      apply hHC'.2 _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) hK
      rw [eq_bot_iff]
      rintro z ⟨hzH, hzK⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK
      have := hψH (r • x) hzH (by rw [map_smul, h0, smul_zero])
      simpa using this
    let G₃ : Submodule R (M × M) :=
      (C'.comap F.subtype).map (F.subtype.prod (N₁.subtype ∘ₗ ψ))
    have hG₃ : IsPartialIso F N₁ G₃ := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩; exact ⟨x.property, (ψ x).property⟩
      · rintro _ ⟨x, -, rfl⟩ h1
        have : x = 0 := Subtype.ext h1
        simp [this]
      · rintro _ ⟨x, hx, rfl⟩ h2
        have : ψ x = 0 := Subtype.ext h2
        exact hψC' x hx this
    have hG₂G₃ : G₂ ≤ G₃ := by
      intro z hz
      have hz1 : z.1 ∈ H := mem_dom.mpr ⟨z.2, by simpa using hz⟩
      refine ⟨⟨z.1, hHF hz1⟩, hHC'.le hz1, ?_⟩
      have h1 := hψ ⟨z.1, hz1⟩
      have h2 := hG₂.1.equiv_apply (x := z.1) (y := z.2) (by simpa using hz)
      have e : Submodule.inclusion hHF ⟨z.1, hz1⟩ = ⟨z.1, hHF hz1⟩ := rfl
      rw [e] at h1
      ext
      · rfl
      · change ((ψ ⟨z.1, hHF hz1⟩ : N₁) : M) = z.2
        rw [h1]; exact h2
    have hle := hG₂.2 hG₃ hG₂G₃
    have hC'H : C' ≤ H := by
      intro c hc
      exact dom_mono hle (mem_dom.mpr ⟨_, ⟨⟨c, hC'F hc⟩, hc, rfl⟩⟩)
    rwa [le_antisymm hC'H hHC'.le] at hC's
  -- the decomposition
  obtain ⟨Hc, hHc⟩ := hHs
  set D := Hc ⊓ F
  set P := H ⊔ (N₁ ⊔ N₂)
  have hDF : D ≤ F := inf_le_right
  have hHD : H ⊔ D = F := by
    rw [← sup_inf_assoc_of_le Hc hHF, hHc.sup_eq_top, top_inf_eq]
  have hDH : Disjoint D H := (hHc.disjoint.mono_right inf_le_left).symm
  have hDP : IsCompl D P := by
    refine ⟨hDH.disjoint_sup_right_of_disjoint_sup_left ?_, ?_⟩
    · rw [sup_comm, hHD]; exact hF.disjoint.symm
    · rw [codisjoint_iff, ← sup_assoc, sup_comm D H, hHD, sup_comm]; exact hF.sup_eq_top
  have hDsq : SqFree D := hFsq.mono hDF
  -- orthogonality
  have key : ∀ X Z : Submodule R M, X ≤ D → Z ≤ N₁ → Nonempty (X ≃ₗ[R] Z) → X = ⊥ := by
    rintro X Z hXD hZN ⟨τ⟩
    have hY0 : H₁ ⊓ Z = ⊥ := by
      obtain ⟨A₀, hA₀, ⟨a⟩⟩ := exists_le_equiv θ.symm (inf_le_left : H₁ ⊓ Z ≤ H₁)
      obtain ⟨B₀, hB₀, ⟨b⟩⟩ := exists_le_equiv τ.symm (inf_le_right : H₁ ⊓ Z ≤ Z)
      have := hFsq A₀ B₀ (hA₀.trans hHF) (hB₀.trans (hXD.trans hDF))
        (hDH.symm.mono hA₀ (hB₀.trans hXD)) ⟨a.symm.trans b⟩
      exact eq_bot_of_equiv_bot a this
    exact noEmb X Z (hXD.trans hDF) (hDH.symm.mono_right hXD) hZN (disjoint_iff.mpr hY0) ⟨τ⟩
  have hHN : Disjoint H (N₁ ⊔ N₂) := hF.symm.disjoint.mono_left hHF
  have hOrth : Orth D P := by
    rintro U V hU hV ⟨e⟩
    by_contra hU0
    obtain ⟨V', hV'V, hV'0, Z, hZ, ⟨a⟩⟩ := exists_equiv_of_le_sup hHN hV (ne_bot_of_equiv e hU0)
    obtain ⟨U₁, hU₁U, ⟨b⟩⟩ := exists_le_equiv e.symm hV'V
    have hU₁0 : U₁ ≠ ⊥ := ne_bot_of_equiv b hV'0
    have hU₁D : U₁ ≤ D := hU₁U.trans hU
    rcases hZ with hZH | hZN
    · exact hU₁0 (hFsq U₁ Z (hU₁D.trans hDF) (hZH.trans hHF) (hDH.mono hU₁D hZH)
        ⟨b.symm.trans a⟩)
    · obtain ⟨Z', hZ'Z, hZ'0, W, hW, ⟨c⟩⟩ :=
        exists_equiv_of_le_sup hN hZN (ne_bot_of_equiv a hV'0)
      obtain ⟨U₂, hU₂U₁, ⟨d⟩⟩ := exists_le_equiv (b.symm.trans a).symm hZ'Z
      have hU₂0 : U₂ ≠ ⊥ := ne_bot_of_equiv d hZ'0
      have hU₂D : U₂ ≤ D := hU₂U₁.trans hU₁D
      rcases hW with hW₁ | hW₂
      · exact hU₂0 (key U₂ W hU₂D hW₁ ⟨d.symm.trans c⟩)
      · obtain ⟨W₁, hW₁, ⟨g⟩⟩ := exists_le_equiv ν.symm hW₂
        exact hU₂0 (key U₂ W₁ hU₂D hW₁ ⟨(d.symm.trans c).trans g⟩)
  -- quasi-injectivity of `P = H ⊕ N₁ ⊕ N₂`
  have hHN₁ : Disjoint H N₁ := hHN.mono_right le_sup_left
  have hHN₂ : Disjoint H N₂ := hHN.mono_right le_sup_right
  have hHs : IsSummand H := ⟨Hc, hHc⟩
  have rHH : RelInj H H := RelInj.of_injective (relInj_of_isSummand hQC hHs hHN₁.symm)
    (Submodule.inclusion hH₁N₁ ∘ₗ θ.toLinearMap)
    ((Submodule.inclusion_injective hH₁N₁).comp θ.injective)
  have rN₁N₁ : RelInj N₁ N₁ := RelInj.of_injective (relInj_of_isSummand hQC hN₁s hN.symm)
    ν.toLinearMap ν.injective
  have rN₂N₂ : RelInj N₂ N₂ := RelInj.of_injective (relInj_of_isSummand hQC hN₂s hN)
    ν.symm.toLinearMap ν.symm.injective
  have toP : ∀ B : Submodule R M, RelInj H B → RelInj N₁ B → RelInj N₂ B → RelInj P B :=
    fun B h1 h2 h3 => RelInj.sup_left h1 (RelInj.sup_left h2 h3 hN) hHN
  have rPH : RelInj P H := toP H rHH (relInj_of_isSummand hQC hHs hHN₁.symm)
    (relInj_of_isSummand hQC hHs hHN₂.symm)
  have rPN₁ : RelInj P N₁ := toP N₁ (relInj_of_isSummand hQC hN₁s hHN₁) rN₁N₁
    (relInj_of_isSummand hQC hN₁s hN.symm)
  have rPN₂ : RelInj P N₂ := toP N₂ (relInj_of_isSummand hQC hN₂s hHN₂)
    (relInj_of_isSummand hQC hN₂s hN) rN₂N₂
  exact ⟨D, P, hDP, hDsq, hOrth, RelInj.sup_right rPH (RelInj.sup_right rPN₁ rPN₂ hN) hHN⟩

end Decomposition

section Types

/-- A linear map injective on `Z` identifies `Z` with its image. -/
noncomputable def equivMapOfInjOn (f : M →ₗ[R] M) {Z : Submodule R M} (hf : Set.InjOn f Z) :
    Z ≃ₗ[R] Z.map f :=
  (LinearEquiv.ofInjective (f ∘ₗ Z.subtype) (fun x y hxy => Subtype.ext (hf x.property y.property hxy))).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))

variable {D P : Submodule R M}

/-- Every nonzero submodule meets `D` or `P`. -/
theorem Decomp.inf_ne_bot (hd : Decomp R M D P) {Z : Submodule R M} (hZ : Z ≠ ⊥) :
    Z ⊓ D ≠ ⊥ ∨ Z ⊓ P ≠ ⊥ := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨hZD, hZP⟩ := hcon
  have hiD := injOn_projection hd.compl (disjoint_iff.mpr hZP)
  have hiP := injOn_projection hd.compl.symm (disjoint_iff.mpr hZD)
  have h0 := hd.orth _ _ (map_projection_le hd.compl) (map_projection_le hd.compl.symm)
    ⟨(equivMapOfInjOn _ hiD).symm.trans (equivMapOfInjOn _ hiP)⟩
  exact hZ (eq_bot_of_equiv_bot (equivMapOfInjOn _ hiD) h0)

theorem Decomp.isEssentialIn (hd : Decomp R M D P) (Z : Submodule R M) :
    IsEssentialIn (Z ⊓ D ⊔ Z ⊓ P) Z := by
  refine ⟨sup_le inf_le_left inf_le_left, fun K hK hK0 hcon => ?_⟩
  rcases hd.inf_ne_bot hK0 with h | h
  · exact h (le_bot_iff.mp
      ((le_inf ((inf_le_inf_right D hK).trans le_sup_left) inf_le_left).trans hcon.le))
  · exact h (le_bot_iff.mp
      ((le_inf ((inf_le_inf_right P hK).trans le_sup_right) inf_le_left).trans hcon.le))

/-- Being disjoint from `P` passes to isomorphic submodules. -/
theorem Decomp.disjoint_P (hd : Decomp R M D P) {A B : Submodule R M} (hA : Disjoint A P)
    (e : A ≃ₗ[R] B) : Disjoint B P := by
  obtain ⟨W₁, hW₁, ⟨a⟩⟩ := exists_le_equiv e.symm (inf_le_left : B ⊓ P ≤ B)
  have hi := injOn_projection hd.compl (hA.mono_left hW₁)
  have := hd.orth _ _ (map_projection_le hd.compl) inf_le_right
    ⟨(equivMapOfInjOn _ hi).symm.trans a.symm⟩
  exact disjoint_iff.mpr (eq_bot_of_equiv_bot (a.trans (equivMapOfInjOn _ hi)) this)

/-- Being disjoint from `D` passes to isomorphic submodules. -/
theorem Decomp.disjoint_D (hd : Decomp R M D P) {A B : Submodule R M} (hA : Disjoint A D)
    (e : A ≃ₗ[R] B) : Disjoint B D := by
  obtain ⟨W₁, hW₁, ⟨a⟩⟩ := exists_le_equiv e.symm (inf_le_left : B ⊓ D ≤ B)
  have hi := injOn_projection hd.compl.symm (hA.mono_left hW₁)
  have := hd.orth _ _ inf_le_right (map_projection_le hd.compl.symm)
    ⟨a.trans (equivMapOfInjOn _ hi)⟩
  exact disjoint_iff.mpr this

/-- An injective-on-`C` map that is injective on an essential submodule `J ≤ C`. -/
theorem injective_of_isEssentialIn {C J : Submodule R M} {N : Type u} [AddCommGroup N]
    [Module R N] (β : C →ₗ[R] N) (hJ : IsEssentialIn J C)
    (hβ : ∀ x : C, (x : M) ∈ J → β x = 0 → x = 0) : Function.Injective β := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hne
  have hne' : (x : M) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨r, hr0, hrJ⟩ := exists_smul_mem_of_isEssentialIn hJ x.property hne'
  have := hβ (r • x) hrJ (by rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero])
  exact hr0 (by simpa using congrArg Subtype.val this)

/-- **The quasi-injective part.**  `T ≅ J ≤ₑ C` for summands `T`, `C` disjoint from `D`
forces `J = C`. -/
theorem Decomp.eq_of_disjoint_D (hQC : IsQC R M) (hd : Decomp R M D P) {T C J : Submodule R M}
    (hT : IsSummand T) (hTD : Disjoint T D) (hCD : Disjoint C D)
    (hJ : IsEssentialIn J C) (ψ : T ≃ₗ[R] J) : J = C := by
  have hc := hd.compl.symm
  have hiT := injOn_projection hc hTD
  have hiC := injOn_projection hc hCD
  have hr : RelInj (C.map (P.projection D hc)) (T.map (P.projection D hc)) :=
    RelInj.of_le_of_isSummand hd.qi (map_projection_le hc)
      (isSummand_map_projection hQC hc hT hTD) (map_projection_le hc)
  have hr' : RelInj C T := RelInj.of_equiv_right
    (RelInj.of_injective hr (equivMapOfInjOn _ hiC).toLinearMap (equivMapOfInjOn _ hiC).injective)
    (equivMapOfInjOn _ hiT).symm
  obtain ⟨β, hβ⟩ := hr' J hJ.le ψ.symm.toLinearMap
  have hinj : Function.Injective β := injective_of_isEssentialIn β hJ (fun x hx h0 => by
    have := hβ ⟨x, hx⟩
    have e : Submodule.inclusion hJ.le ⟨x, hx⟩ = x := rfl
    rw [e, h0] at this
    have h1 : ψ.symm ⟨x, hx⟩ = 0 := this.symm
    have h1 : (⟨x, hx⟩ : J) = 0 := ψ.symm.injective (h1.trans (map_zero _).symm)
    exact Subtype.ext (by simpa using congrArg Subtype.val h1))
  refine le_antisymm hJ.le fun c hc => ?_
  set j : J := ψ (β ⟨c, hc⟩)
  have hj : β (Submodule.inclusion hJ.le j) = β ⟨c, hc⟩ := by
    rw [hβ j]; simp [j]
  have := congrArg Subtype.val (hinj hj)
  change (j : M) = c at this
  rw [← this]; exact j.property

end Types

section Sub

variable {D Q : Submodule R M}

theorem isSummand_comap {X : Submodule R M} (hX : X ≤ D)
    (hXs : IsSummand X) : IsSummand (X.comap D.subtype) := by
  obtain ⟨X', hX'⟩ := hXs
  refine ⟨X'.comap D.subtype, ?_, ?_⟩
  · rw [disjoint_iff, ← Submodule.comap_inf, hX'.inf_eq_bot, Submodule.comap_bot,
      Submodule.ker_subtype]
  · rw [codisjoint_iff, eq_top_iff]
    intro d _
    obtain ⟨x, hx, x', hx', hxx⟩ := Submodule.mem_sup.mp
      (hX'.sup_eq_top ▸ Submodule.mem_top : (d : M) ∈ X ⊔ X')
    have hx'D : x' ∈ D := by
      have : x' = d - x := by rw [← hxx]; abel
      rw [this]; exact sub_mem d.property (hX hx)
    refine Submodule.mem_sup.mpr ⟨⟨x, hX hx⟩, hx, ⟨x', hx'D⟩, hx', Subtype.ext hxx⟩

theorem isSummand_map (hD : IsCompl D Q) {Y : Submodule R D} (hY : IsSummand Y) :
    IsSummand (Y.map D.subtype) := by
  obtain ⟨Y', hY'⟩ := hY
  have hmap : Y.map D.subtype ⊔ Y'.map D.subtype = D := by
    rw [← Submodule.map_sup, hY'.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  refine ⟨Y'.map D.subtype ⊔ Q, ?_, ?_⟩
  · refine Disjoint.disjoint_sup_right_of_disjoint_sup_left
      (Submodule.disjoint_map D.injective_subtype hY'.disjoint) ?_
    rw [hmap]; exact hD.disjoint
  · rw [codisjoint_iff, ← sup_assoc, hmap]; exact hD.sup_eq_top

theorem isEssentialIn_comap {X Y : Submodule R M} (h : IsEssentialIn X Y) :
    IsEssentialIn (X.comap D.subtype) (Y.comap D.subtype) := by
  refine ⟨Submodule.comap_mono h.le, fun K hK hK0 hcon => ?_⟩
  have hK' : K.map D.subtype ≤ Y := Submodule.map_le_iff_le_comap.mpr hK
  have hK'0 : K.map D.subtype ≠ ⊥ := by
    intro h0
    exact hK0 (Submodule.map_injective_of_injective D.injective_subtype
      (by rw [h0, Submodule.map_bot]))
  obtain ⟨x, ⟨hxX, ⟨d, hd, rfl⟩⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (h.2 _ hK' hK'0)
  have : d ∈ X.comap D.subtype ⊓ K := ⟨hxX, hd⟩
  rw [hcon, Submodule.mem_bot] at this
  exact hx0 (by rw [this]; rfl)

theorem isQC_sub (hQC : IsQC R M) (hD : IsCompl D Q) : IsQC R D where
  c1 X := by
    obtain ⟨C, hCs, hXC, hCD⟩ := exists_closure_le hQC ⟨Q, hD⟩
      (show X.map D.subtype ≤ D by rintro _ ⟨x, -, rfl⟩; exact x.property)
    refine ⟨C.comap D.subtype, isSummand_comap hCD hCs, ?_⟩
    have := isEssentialIn_comap (D := D) hXC
    rwa [Submodule.comap_map_eq_of_injective D.injective_subtype] at this
  c3 S T hS hT hST := by
    have h := hQC.c3 _ _ (isSummand_map hD hS) (isSummand_map hD hT)
      (Submodule.disjoint_map D.injective_subtype hST)
    rw [← Submodule.map_sup] at h
    have := isSummand_comap (by rintro _ ⟨x, -, rfl⟩; exact x.property) h
    rwa [Submodule.comap_map_eq_of_injective D.injective_subtype] at this

theorem modDF_sub (hsq : SqFree D) : ModDF R D := by
  rintro S ⟨B, hSB⟩ ⟨e⟩
  let j : D →ₗ[R] D := S.subtype ∘ₗ e.toLinearMap
  have hj : Function.Injective j := S.injective_subtype.comp e.injective
  have hBS : B.map j ≤ S := by rintro _ ⟨b, -, rfl⟩; exact (e b).property
  have hX : B.map D.subtype = ⊥ := by
    refine hsq _ _ (by rintro _ ⟨x, -, rfl⟩; exact x.property) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
      ?_ ⟨(Submodule.equivMapOfInjective _ D.injective_subtype B).symm.trans
        ((Submodule.equivMapOfInjective j hj B).trans
          (Submodule.equivMapOfInjective _ D.injective_subtype _))⟩
    refine Submodule.disjoint_map D.injective_subtype ?_
    exact hSB.disjoint.symm.mono_right hBS
  have hB : B = ⊥ := Submodule.map_injective_of_injective D.injective_subtype
    (by rw [hX, Submodule.map_bot])
  have := hSB.sup_eq_top
  rwa [hB, sup_bot_eq] at this

end Sub

section Main

variable {D P : Submodule R M}

/-- Every monomorphism with essential image is onto. -/
def EssMonoOnto (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ h : M →ₗ[R] M, Function.Injective h → IsEssential (LinearMap.range h) → Function.Surjective h

/-- **The directly finite part.**  Inside the square-free summand `D`, `T ≅ J ≤ₑ C` for summands
`T`, `C ≤ D` forces `J = C`: the cancellation `QuasiContIC.nonempty_equiv_compl_of_essential` in `D`
gives an essential monomorphism of `D`, hence of `M`, which must be onto. -/
theorem Decomp.eq_of_le_D (hQC : IsQC R M) (hd : Decomp R M D P) (hM : EssMonoOnto R M)
    {T C J : Submodule R M} (hT : IsSummand T) (hC : IsSummand C) (hTD : T ≤ D) (hCD : C ≤ D)
    (hJ : IsEssentialIn J C) (ψ : T ≃ₗ[R] J) : J = C := by
  have hDc := hd.compl
  obtain ⟨B₁, h₁⟩ := isSummand_comap hTD hT
  obtain ⟨B₂, h₂⟩ := isSummand_comap hCD hC
  set A₁ := T.comap D.subtype
  set A₂ := C.comap D.subtype
  set N₂ := J.comap D.subtype
  have hN₂A₂ : N₂ ≤ A₂ := Submodule.comap_mono hJ.le
  let φ : A₁ ≃ₗ[R] N₂ := (Submodule.comapSubtypeEquivOfLe hTD).trans
    (ψ.trans (Submodule.comapSubtypeEquivOfLe (hJ.le.trans hCD)).symm)
  obtain ⟨χ⟩ := QuasiContIC.nonempty_equiv_compl_of_essential (isQC_sub hQC hDc) (modDF_sub hd.sqFree)
    h₁ h₂ (isEssentialIn_self A₁) (isEssentialIn_comap (D := D) hJ) φ
  let h : D →ₗ[R] D := LinearMap.ofIsCompl h₁ (N₂.subtype ∘ₗ φ.toLinearMap)
    (B₂.subtype ∘ₗ χ.toLinearMap)
  have hrange : LinearMap.range h = N₂ ⊔ B₂ := by
    rw [LinearMap.range_ofIsCompl, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
      LinearEquiv.range, Submodule.map_top, Submodule.map_top, Submodule.range_subtype,
      Submodule.range_subtype]
  have hsplit : ∀ x : D, ∃ a : A₁, ∃ b : B₁, x = a + b := fun x => by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (h₁.sup_eq_top ▸ Submodule.mem_top : x ∈ A₁ ⊔ B₁)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩
  have hhab : ∀ (a : A₁) (b : B₁), h (a + b) = (φ a : D) + (χ b : D) := fun a b => by
    rw [map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right]; rfl
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨a, b, rfl⟩ := hsplit x
    rw [LinearMap.mem_ker, hhab] at hx
    have hφ : (φ a : D) = 0 := by
      have hm : (φ a : D) ∈ A₂ ⊓ B₂ := ⟨hN₂A₂ (φ a).property, by
        rw [eq_neg_of_add_eq_zero_left hx]; exact B₂.neg_mem (χ b).property⟩
      simpa using h₂.disjoint.le_bot hm
    have hχ : (χ b : D) = 0 := by rw [hφ, zero_add] at hx; exact hx
    have ha : a = 0 := φ.injective (Subtype.ext (by simpa using hφ))
    have hb : b = 0 := χ.injective (Subtype.ext (by simpa using hχ))
    rw [ha, hb]; simp
  have hess : IsEssentialIn (LinearMap.range h) ⊤ := by
    rw [hrange, ← h₂.sup_eq_top]
    exact (isEssentialIn_comap (D := D) hJ).sup_right h₂.disjoint
  -- extend by the identity on `P`
  let hM' : M →ₗ[R] M := LinearMap.ofIsCompl hDc (D.subtype ∘ₗ h) P.subtype
  have hsplitM : ∀ m : M, ∃ d : D, ∃ p : P, m = d + p := fun m => by
    obtain ⟨d, hd', p, hp, hdp⟩ := Submodule.mem_sup.mp
      (hDc.sup_eq_top ▸ Submodule.mem_top : m ∈ D ⊔ P)
    exact ⟨⟨d, hd'⟩, ⟨p, hp⟩, hdp.symm⟩
  have hM'dp : ∀ (d : D) (p : P), hM' (d + p) = (h d : M) + p := fun d p => by
    rw [map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right]; rfl
  have hDP0 : ∀ (d : D) (p : P), (d : M) + p = 0 → d = 0 ∧ p = 0 := fun d p h0 => by
    have hm : (d : M) ∈ D ⊓ P := ⟨d.property, by
      rw [eq_neg_of_add_eq_zero_left h0]; exact P.neg_mem p.property⟩
    have hd0 : (d : M) = 0 := by simpa using hDc.disjoint.le_bot hm
    rw [hd0, zero_add] at h0
    exact ⟨Subtype.ext hd0, Subtype.ext h0⟩
  have hinjM : Function.Injective hM' := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    obtain ⟨d, p, rfl⟩ := hsplitM m
    rw [LinearMap.mem_ker, hM'dp] at hm
    obtain ⟨h1, h2⟩ := hDP0 _ _ hm
    have : d = 0 := hinj (by rw [h1, map_zero])
    rw [this, h2, Submodule.mem_bot]; simp
  have hessM : IsEssential (LinearMap.range hM') := by
    rw [LinearMap.range_ofIsCompl, LinearMap.range_comp, Submodule.range_subtype,
      ← isEssentialIn_top_iff, ← hDc.sup_eq_top]
    have := isEssentialIn_map_of_injective D.subtype D.injective_subtype hess
    rw [Submodule.map_top, Submodule.range_subtype] at this
    exact this.sup_right hDc.disjoint
  have hsurj := hM hM' hinjM hessM
  have htop : N₂ ⊔ B₂ = ⊤ := by
    rw [← hrange, eq_top_iff]
    intro x _
    obtain ⟨m, hm⟩ := hsurj x
    obtain ⟨d, p, rfl⟩ := hsplitM m
    rw [hM'dp] at hm
    have h0 : ((h d - x : D) : M) + p = 0 := by
      rw [Submodule.coe_sub, ← hm]; abel
    obtain ⟨h1, -⟩ := hDP0 _ _ h0
    exact ⟨d, (sub_eq_zero.mp h1)⟩
  have hNA : N₂ = A₂ := by
    have := sup_inf_assoc_of_le B₂ hN₂A₂
    rw [htop, top_inf_eq, inf_comm, h₂.inf_eq_bot, sup_bot_eq] at this
    exact this.symm
  have hJD : J ≤ D := hJ.le.trans hCD
  rw [← inf_eq_right.mpr hJD, ← inf_eq_right.mpr hCD, ← Submodule.map_comap_subtype,
    ← Submodule.map_comap_subtype]
  exact congrArg _ hNA

/-- **Corollary 2.32 + Lemma 3.14, the core.**  In a quasi-continuous module whose essential
monomorphisms are onto, `T ≅ I ≤ₑ S` with `T`, `S` summands forces `I = S`. -/
theorem eq_of_equiv_of_isEssentialIn (hQC : IsQC R M) (hM : EssMonoOnto R M)
    {T S I : Submodule R M} (hT : IsSummand T) (hS : IsSummand S) (hI : IsEssentialIn I S)
    (ψ : T ≃ₗ[R] I) : I = S := by
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  have hDP := hd.compl.disjoint
  -- split `T`
  obtain ⟨TD, hTDs, hA, hTDT⟩ := exists_closure_le hQC hT (inf_le_left : T ⊓ D ≤ T)
  obtain ⟨TP, hTPs, hB, hTPT⟩ := exists_closure_le hQC hT (inf_le_left : T ⊓ P ≤ T)
  have hTDP : Disjoint TD P :=
    disjoint_of_isEssentialIn hA (isEssentialIn_self P) (hDP.mono_left inf_le_right)
  have hTPD : Disjoint TP D :=
    disjoint_of_isEssentialIn hB (isEssentialIn_self D) (hDP.symm.mono_left inf_le_right)
  have hTDTP : Disjoint TD TP :=
    disjoint_of_isEssentialIn hA hB (hDP.mono inf_le_right inf_le_right)
  have hTeq : TD ⊔ TP = T := by
    obtain ⟨W, hW⟩ := hQC.c3 _ _ hTDs hTPs hTDTP
    exact eq_of_isSummand_of_isEssentialIn ⟨W, hW⟩
      ((hd.isEssentialIn T).mono_left (sup_le_sup hA.le hB.le) (sup_le hTDT hTPT))
  -- push the pieces through `ψ`
  let ψM : T →ₗ[R] M := I.subtype ∘ₗ ψ.toLinearMap
  have hψM : Function.Injective ψM := I.injective_subtype.comp ψ.injective
  set JD := (TD.comap T.subtype).map ψM
  set JP := (TP.comap T.subtype).map ψM
  let ψD : TD ≃ₗ[R] JD := (Submodule.comapSubtypeEquivOfLe hTDT).symm.trans
    (Submodule.equivMapOfInjective ψM hψM _)
  let ψP : TP ≃ₗ[R] JP := (Submodule.comapSubtypeEquivOfLe hTPT).symm.trans
    (Submodule.equivMapOfInjective ψM hψM _)
  have hJI : JD ⊔ JP = I := by
    have hc : TD.comap T.subtype ⊔ TP.comap T.subtype = ⊤ := by
      apply Submodule.map_injective_of_injective T.injective_subtype
      rw [Submodule.map_sup, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
        inf_eq_right.mpr hTDT, inf_eq_right.mpr hTPT, hTeq, Submodule.map_top,
        Submodule.range_subtype]
    rw [← Submodule.map_sup, hc, Submodule.map_top, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  have hJDJP : Disjoint JD JP := by
    refine Submodule.disjoint_map hψM ?_
    rw [disjoint_iff, ← Submodule.comap_inf, hTDTP.eq_bot, Submodule.comap_bot,
      Submodule.ker_subtype]
  have hJDP : Disjoint JD P := hd.disjoint_P hTDP ψD
  have hJPD : Disjoint JP D := hd.disjoint_D hTPD ψP
  have hJDS : JD ≤ S := (le_sup_left.trans hJI.le).trans hI.le
  have hJPS : JP ≤ S := (le_sup_right.trans hJI.le).trans hI.le
  obtain ⟨CD, hCDs, hJC, -⟩ := exists_closure_le hQC hS hJDS
  obtain ⟨CP, hCPs, hJC', -⟩ := exists_closure_le hQC hS hJPS
  have hCDP : Disjoint CD P := disjoint_of_isEssentialIn hJC (isEssentialIn_self P) hJDP
  have hCPD : Disjoint CP D := disjoint_of_isEssentialIn hJC' (isEssentialIn_self D) hJPD
  -- the quasi-injective part
  have hP : JP = CP := hd.eq_of_disjoint_D hQC hTPs hTPD hCPD hJC' ψP
  -- the directly finite part, moved into `D`
  have hD : JD = CD := by
    set p := D.projection P hd.compl
    have hiT := injOn_projection hd.compl hTDP
    have hiC := injOn_projection hd.compl hCDP
    have hiJ := injOn_projection hd.compl hJDP
    have := hd.eq_of_le_D hQC hM (isSummand_map_projection hQC hd.compl hTDs hTDP)
      (isSummand_map_projection hQC hd.compl hCDs hCDP) (map_projection_le hd.compl)
      (map_projection_le hd.compl) (isEssentialIn_map_of_injOn p hiC hJC)
      ((equivMapOfInjOn p hiT).symm.trans (ψD.trans (equivMapOfInjOn p hiJ)))
    refine le_antisymm hJC.le fun c hc => ?_
    obtain ⟨j, hj, hjc⟩ : p c ∈ JD.map p := this ▸ Submodule.mem_map_of_mem hc
    rw [hiC (hJC.le hj) hc hjc] at hj
    exact hj
  have hCC : Disjoint CD CP := disjoint_of_isEssentialIn hJC hJC' hJDJP
  obtain ⟨W, hW⟩ := hQC.c3 _ _ hCDs hCPs hCC
  rw [← hJI, hD, hP] at hI ⊢
  exact eq_of_isSummand_of_isEssentialIn ⟨W, hW⟩ hI

/-- **Mohamed–Müller Lemma 3.14**: a quasi-continuous module whose essential monomorphisms are
onto satisfies (C2). -/
theorem isSummand_of_equiv (hQC : IsQC R M) (hM : EssMonoOnto R M) {I A : Submodule R M}
    (hA : IsSummand A) (e : I ≃ₗ[R] A) : IsSummand I := by
  obtain ⟨S, hS, hIS⟩ := hQC.c1 I
  rw [eq_of_equiv_of_isEssentialIn hQC hM hA hS hIS e.symm]
  exact hS

end Main

end QCTypes

end DartLean
