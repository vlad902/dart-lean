module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

/-! # Two-sided ideals, traces and square-free modules over left FPF rings

Generic tools for `T_102281` (NI ∧ left FPF ⟹ left McCoy). Two-sided ideals are left ideals
`I : Submodule R R` with `TS I` (closed under right multiplication). `core L` is the largest
two-sided ideal inside a left ideal `L`.

* `exists_separator` — over a left FPF ring, disjoint two-sided ideals `A`, `B` have an element
  acting as the identity on `A` and as zero on `B` (the trace of the faithful `R/A ⊕ R/B` is `R`).
* `isEssential_of_meets`, `isEssentialIn_of_meets` — over a left FPF ring a two-sided ideal
  meeting every nonzero two-sided ideal (inside `H`) is an essential left submodule (of `H`).
* `Zid J` — the elements killed by a left submodule essential in `J`; `exists_prime` puts it in a
  prime two-sided ideal containing the Jacobson radical (the core of a maximal left ideal).
* `SqFree.map_of_injOn`, `SqFree.of_isEssentialIn`, `isEssentialIn_comap_of_sqFree`,
  `eq_zero_of_add_eq_zero` — square-free modules: transport, essential extensions, maps between
  disjoint submodules have essential kernel, injective maps on disjoint pieces have independent
  images.
-/

namespace DartLean.FPFSqFree

open QCTypes

universe u

section Modules

variable {R : Type u} [Ring R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A linear map injective on `Z` identifies `Z` with its image. -/
noncomputable def equivMapInjOn (f : M →ₗ[R] N) {Z : Submodule R M} (hf : Set.InjOn f Z) :
    Z ≃ₗ[R] Z.map f :=
  (LinearEquiv.ofInjective (f ∘ₗ Z.subtype)
    (fun x y hxy => Subtype.ext (hf x.property y.property hxy))).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))

theorem map_eq_bot_iff_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    {K : Submodule R M} : K.map f = ⊥ ↔ K = ⊥ := by
  rw [← Submodule.map_bot f]
  exact (Submodule.map_injective_of_injective hf).eq_iff

theorem map_inf_comap (f : M →ₗ[R] N) (X : Submodule R M) (W : Submodule R N) :
    (X ⊓ W.comap f).map f = X.map f ⊓ W := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxW⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- Square-freeness is carried along a map injective on the module. -/
theorem SqFree.map_of_injOn {F : Submodule R M} (h : SqFree F) (f : M →ₗ[R] N)
    (hf : Set.InjOn f F) : SqFree (F.map f) := by
  intro X Y hX hY hXY ⟨σ⟩
  set X' := F ⊓ X.comap f
  set Y' := F ⊓ Y.comap f
  have hmX : X'.map f = X := by
    rw [map_inf_comap]; exact inf_eq_right.mpr hX
  have hmY : Y'.map f = Y := by
    rw [map_inf_comap]; exact inf_eq_right.mpr hY
  have hX'F : X' ≤ F := inf_le_left
  have hY'F : Y' ≤ F := inf_le_left
  have eX : X' ≃ₗ[R] X :=
    (equivMapInjOn f (hf.mono hX'F)).trans (LinearEquiv.ofEq _ _ hmX)
  have eY : Y' ≃ₗ[R] Y :=
    (equivMapInjOn f (hf.mono hY'F)).trans (LinearEquiv.ofEq _ _ hmY)
  have hd : Disjoint X' Y' := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    have h0 : f x ∈ X ⊓ Y := ⟨hx.2, hy.2⟩
    rw [hXY.eq_bot, Submodule.mem_bot] at h0
    exact hf hx.1 F.zero_mem (by rw [h0, map_zero])
  have := h X' Y' hX'F hY'F hd ⟨(eX.trans σ).trans eY.symm⟩
  rw [← hmX, this, Submodule.map_bot]

/-- Square-freeness pulls back along a map injective on the module. -/
theorem SqFree.of_map_injOn {F : Submodule R M} (f : M →ₗ[R] N) (hf : Set.InjOn f F)
    (h : SqFree (F.map f)) : SqFree F := by
  intro X Y hX hY hXY ⟨σ⟩
  have hXm : X.map f ≤ F.map f := Submodule.map_mono hX
  have hYm : Y.map f ≤ F.map f := Submodule.map_mono hY
  have hd : Disjoint (X.map f) (Y.map f) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have : y = x := hf (hY hy) (hX hx) hxy
    subst this
    have := hXY.le_bot ⟨hx, hy⟩
    rw [Submodule.mem_bot] at this
    rw [this, map_zero]
  have e := ((equivMapInjOn f (hf.mono hX)).symm.trans σ).trans (equivMapInjOn f (hf.mono hY))
  have h0 := h _ _ hXm hYm hd ⟨e⟩
  rw [eq_bot_iff]
  intro x hx
  have : f x ∈ X.map f := ⟨x, hx, rfl⟩
  rw [h0, Submodule.mem_bot] at this
  exact (Submodule.mem_bot R).mpr (hf (hX hx) F.zero_mem (by rw [this, map_zero]))

/-- Square-freeness passes to essential extensions. -/
theorem SqFree.of_isEssentialIn {A B : Submodule R M} (h : SqFree A) (hAB : IsEssentialIn A B) :
    SqFree B := by
  intro X Y hX hY hXY ⟨σ⟩
  by_contra hX0
  let g : X →ₗ[R] M := Y.subtype ∘ₗ σ.toLinearMap
  have hg : Function.Injective g := Y.injective_subtype.comp σ.injective
  set K : Submodule R X := A.comap X.subtype
  have hK : K ≠ ⊥ := by
    intro hK
    apply hAB.2 X hX hX0
    rw [eq_bot_iff]
    rintro x ⟨hxA, hxX⟩
    have : (⟨x, hxX⟩ : X) ∈ K := hxA
    rw [hK, Submodule.mem_bot] at this
    exact (Submodule.mem_bot R).mpr (congrArg Subtype.val this)
  have hKg : K.map g ≠ ⊥ := fun h0 => hK ((map_eq_bot_iff_of_injective hg).mp h0)
  have hKgB : K.map g ≤ B := fun y ⟨x, _, hx⟩ => hx ▸ hY (σ x).property
  set K₂ : Submodule R X := K ⊓ A.comap g
  have hK₂ : K₂ ≠ ⊥ := by
    intro h0
    apply hAB.2 _ hKgB hKg
    rw [eq_bot_iff]
    rintro y ⟨hyA, x, hxK, rfl⟩
    have : x ∈ K₂ := ⟨hxK, hyA⟩
    rw [h0, Submodule.mem_bot] at this
    rw [this, map_zero]; exact Submodule.zero_mem _
  have h1 : K₂.map X.subtype ≤ A := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.1
  have h2 : K₂.map g ≤ A := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hd : Disjoint (K₂.map X.subtype) (K₂.map g) := by
    refine hXY.mono ?_ ?_
    · rintro _ ⟨x, -, rfl⟩; exact x.property
    · rintro _ ⟨x, -, rfl⟩; exact (σ x).property
  have e : (K₂.map X.subtype) ≃ₗ[R] (K₂.map g) :=
    (Submodule.equivMapOfInjective _ X.injective_subtype K₂).symm.trans
      (Submodule.equivMapOfInjective _ hg K₂)
  have h0 := h _ _ h1 h2 hd ⟨e⟩
  exact hK₂ ((map_eq_bot_iff_of_injective X.injective_subtype).mp h0)

/-- **Maps between disjoint pieces of a square-free module have essential kernel**, in the
form used below: if `f` sends an essential part of `W` into `N ⊕ V` (with `V`, `W` disjoint
submodules of a square-free `U`), then it sends an essential part of `W` into `N`. -/
theorem isEssentialIn_comap_of_sqFree {U V W L : Submodule R M} (hU : SqFree U) (hV : V ≤ U)
    (hW : W ≤ U) (hVW : Disjoint V W) (hLV : Disjoint L V) (f : M →ₗ[R] M)
    (hess : IsEssentialIn (W ⊓ (L ⊔ V).comap f) W) : IsEssentialIn (W ⊓ L.comap f) W := by
  refine ⟨inf_le_left, fun K hKW hK0 hcon => ?_⟩
  set K' := K ⊓ (L ⊔ V).comap f
  have hK' : K' ≠ ⊥ := by
    intro h0
    apply hess.2 K hKW hK0
    rw [eq_bot_iff]
    rintro x ⟨⟨-, hx⟩, hxK⟩
    have : x ∈ K' := ⟨hxK, hx⟩
    rwa [h0] at this
  let σ := sumEquiv hLV
  let fK : K' →ₗ[R] ↥(L ⊔ V) := (f.domRestrict K').codRestrict (L ⊔ V) fun x => x.property.2
  let g : K' →ₗ[R] M := V.subtype ∘ₗ LinearMap.snd R L V ∘ₗ σ.symm.toLinearMap ∘ₗ fK
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h0 : ((σ.symm (fK x)).2 : M) = 0 := hx
    have hsum := coe_sumEquiv_symm hLV (fK x)
    rw [h0, add_zero] at hsum
    have hfx : f x ∈ L := by
      have h' : f x = ((σ.symm (fK x)).1 : M) := hsum.symm
      rw [h']; exact (σ.symm (fK x)).1.property
    have : (x : M) ∈ (W ⊓ L.comap f) ⊓ K := ⟨⟨hKW x.property.1, hfx⟩, x.property.1⟩
    rw [hcon, Submodule.mem_bot] at this
    exact (Submodule.mem_bot R).mpr (Subtype.ext this)
  have hrange : LinearMap.range g ≤ V := by
    rintro _ ⟨x, rfl⟩; exact (σ.symm (fK x)).2.property
  have hKU : K' ≤ U := (inf_le_left.trans hKW).trans hW
  have hd : Disjoint K' (LinearMap.range g) :=
    hVW.symm.mono (inf_le_left.trans hKW) hrange
  have e : K' ≃ₗ[R] LinearMap.range g := LinearEquiv.ofInjective g hg
  exact hK' (hU K' _ hKU (hrange.trans hV) hd ⟨e⟩)

/-- **Independent images.** If `f` is injective on `X` and `g` on `Y`, where `X`, `Y` are
disjoint submodules of a square-free `U`, then `f x + g y = 0` forces `x = 0` and `y = 0`. -/
theorem eq_zero_of_add_eq_zero {U X Y : Submodule R M} (hU : SqFree U) (hX : X ≤ U)
    (hY : Y ≤ U) (hXY : Disjoint X Y) (f g : M →ₗ[R] N) (hf : Set.InjOn f X)
    (hg : Set.InjOn g Y) {x y : M} (hx : x ∈ X) (hy : y ∈ Y) (h : f x + g y = 0) :
    x = 0 ∧ y = 0 := by
  set A := X ⊓ (Y.map g).comap f
  set B := Y ⊓ (X.map f).comap g
  have hAB : A.map f = B.map g := by
    rw [map_inf_comap, map_inf_comap, inf_comm]
  have e : A ≃ₗ[R] B :=
    ((equivMapInjOn f (hf.mono inf_le_left)).trans (LinearEquiv.ofEq _ _ hAB)).trans
      (equivMapInjOn g (hg.mono inf_le_left)).symm
  have hA0 := hU A B (inf_le_left.trans hX) (inf_le_left.trans hY)
    (hXY.mono inf_le_left inf_le_left) ⟨e⟩
  have hxA : x ∈ A := ⟨hx, ⟨-y, Y.neg_mem hy, by rw [map_neg, eq_neg_of_add_eq_zero_right h, neg_neg]⟩⟩
  rw [hA0, Submodule.mem_bot] at hxA
  subst hxA
  rw [map_zero, zero_add] at h
  exact ⟨rfl, hg hy Y.zero_mem (by rw [h, map_zero])⟩

/-- Essential in `J` is closed under binary intersection. -/
theorem IsEssentialIn.inf' {A B J : Submodule R M} (hA : IsEssentialIn A J)
    (hB : IsEssentialIn B J) : IsEssentialIn (A ⊓ B) J := by
  have h := (hA.inf_of_le hB.le).trans hB
  rwa [inf_comm] at h

/-- The preimage under `f` of a submodule essential in `J`, intersected with a submodule `K`
that `f` maps into `J`, is essential in `K`. -/
theorem IsEssentialIn.comap_of_mapsTo {A J K : Submodule R M} (hA : IsEssentialIn A J)
    (f : M →ₗ[R] M) (hf : ∀ x ∈ K, f x ∈ J) : IsEssentialIn (K ⊓ A.comap f) K := by
  refine ⟨inf_le_left, fun L hLK hL0 hcon => ?_⟩
  obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL0
  by_cases hfx : f x = 0
  · have : x ∈ (K ⊓ A.comap f) ⊓ L := ⟨⟨hLK hxL, by simp [hfx]⟩, hxL⟩
    rw [hcon, Submodule.mem_bot] at this
    exact hx0 this
  · obtain ⟨r, hr0, hrA⟩ := exists_smul_mem_of_isEssentialIn hA (hf x (hLK hxL)) hfx
    have : r • x ∈ (K ⊓ A.comap f) ⊓ L :=
      ⟨⟨K.smul_mem r (hLK hxL), by simpa using hrA⟩, L.smul_mem r hxL⟩
    rw [hcon, Submodule.mem_bot] at this
    exact hr0 (by rw [← map_smul, this, map_zero])

/-- A relative complement: every `K ≤ U` has `W ≤ U` disjoint from it with `K ⊕ W` essential
in `U`. -/
theorem exists_compl_in {K U : Submodule R M} (hKU : K ≤ U) :
    ∃ W ≤ U, Disjoint K W ∧ IsEssentialIn (K ⊔ W) U := by
  obtain ⟨C, hKC, hC⟩ := exists_disjoint_sup_essential K
  refine ⟨U ⊓ C, inf_le_left, hKC.mono_right inf_le_right, ?_⟩
  have h := (isEssentialIn_top_iff.mpr hC).inf_of_le (le_top : U ≤ ⊤)
  rwa [inf_comm, sup_inf_assoc_of_le C hKU, inf_comm C] at h

/-- Finite intersections of submodules essential in `K` are essential in `K`. -/
theorem isEssentialIn_finset_inf {ι : Type*} (s : Finset ι) (N : ι → Submodule R M)
    {K : Submodule R M} (h : ∀ i ∈ s, IsEssentialIn (K ⊓ N i) K) :
    IsEssentialIn (K ⊓ s.inf N) K := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact ⟨le_rfl, fun K' hK' h => by
      rwa [inf_eq_right.mpr hK']⟩
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    have := IsEssentialIn.inf' (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [inf_inf_inf_comm, inf_idem] at this

theorem exists_ne_zero_of_isEssentialIn {N K : Submodule R M} (h : IsEssentialIn N K)
    (hK : K ≠ ⊥) : ∃ x ∈ N, x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (h.2 K le_rfl hK)
  exact ⟨x, hx.1, hx0⟩

/-- An essential part of a module essential in `D ⊕ U` gives an essential submodule. -/
theorem isEssential_sup_of_isEssentialIn {D U X : Submodule R M} (hDU : Disjoint D U)
    (hX : IsEssentialIn X U) (hess : IsEssential (D ⊔ U)) : IsEssential (D ⊔ X) := by
  have h := (hX.sup_right hDU.symm).trans (isEssentialIn_top_iff.mpr (sup_comm D U ▸ hess))
  rw [sup_comm] at h
  exact isEssentialIn_top_iff.mp h

/-- If `D ⊓ U = 0` and `V, W ≤ U` are disjoint, then `(D ⊔ V) ⊓ (D ⊔ W) ≤ D`. -/
theorem mem_of_mem_sup_of_mem_sup {D U V W : Submodule R M} (hDU : Disjoint D U) (hV : V ≤ U)
    (hW : W ≤ U) (hVW : Disjoint V W) {x : M} (hxV : x ∈ D ⊔ V) (hxW : x ∈ D ⊔ W) : x ∈ D := by
  obtain ⟨d₁, hd₁, v, hv, rfl⟩ := Submodule.mem_sup.mp hxV
  obtain ⟨d₂, hd₂, w, hw, hx⟩ := Submodule.mem_sup.mp hxW
  have h1 : v - w = d₂ - d₁ := by rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hx, add_comm]
  have h2 : v - w = 0 := (Submodule.mem_bot R).mp
    (hDU.le_bot ⟨h1 ▸ D.sub_mem hd₂ hd₁, U.sub_mem (hV hv) (hW hw)⟩)
  have h3 : v = 0 := (Submodule.mem_bot R).mp (hVW.le_bot ⟨hv, sub_eq_zero.mp h2 ▸ hw⟩)
  rw [h3, add_zero]; exact hd₁

theorem disjoint_sup_left_of {D U V W : Submodule R M} (hDU : Disjoint D U) (hV : V ≤ U)
    (hW : W ≤ U) (hVW : Disjoint V W) : Disjoint (D ⊔ W) V := by
  rw [Submodule.disjoint_def]
  intro x hxW hxV
  have hxD := mem_of_mem_sup_of_mem_sup hDU hV hW hVW (Submodule.mem_sup_right hxV) hxW
  exact (Submodule.mem_bot R).mp (hDU.le_bot ⟨hxD, hV hxV⟩)

end Modules


section Ring

variable {R : Type u} [Ring R]

/-- Right multiplication by `b`, as a left-linear endomorphism of `R`. -/
noncomputable def mulR (b : R) : R →ₗ[R] R := LinearMap.toSpanSingleton R R b

@[simp] theorem mulR_apply (b x : R) : mulR b x = x * b := by
  simp [mulR, LinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- `I` is a two-sided ideal: a left ideal closed under right multiplication. -/
def TS (I : Submodule R R) : Prop := ∀ x ∈ I, ∀ r : R, x * r ∈ I

theorem TS.bot : TS (⊥ : Submodule R R) := fun x hx r => by
  rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]

theorem TS.top : TS (⊤ : Submodule R R) := fun _ _ _ => trivial

theorem TS.inf {I J : Submodule R R} (hI : TS I) (hJ : TS J) : TS (I ⊓ J) :=
  fun x hx r => ⟨hI x hx.1 r, hJ x hx.2 r⟩

theorem TS.sup {I J : Submodule R R} (hI : TS I) (hJ : TS J) : TS (I ⊔ J) := by
  intro x hx r
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_mul]
  exact Submodule.add_mem_sup (hI a ha r) (hJ b hb r)

theorem TS.sSup_of_directed {c : Set (Submodule R R)} (hc : ∀ I ∈ c, TS I) (hne : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) : TS (sSup c) := by
  intro x hx r
  obtain ⟨I, hI, hxI⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hx
  exact (le_sSup hI : I ≤ sSup c) (hc I hI x hxI r)

theorem TS.sSup {c : Set (Submodule R R)} (hc : ∀ I ∈ c, TS I) : TS (sSup c) := by
  intro x hx r
  rw [sSup_eq_iSup'] at hx ⊢
  exact Submodule.iSup_induction (fun J : c => (J : Submodule R R))
    (motive := fun x => x * r ∈ ⨆ J : c, (J : Submodule R R)) hx
    (fun I x hx => (le_iSup (fun J : c => (J : Submodule R R)) I) (hc I I.property x hx r))
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun x y hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)

/-- The **core** of a left ideal: the largest two-sided ideal inside it. -/
def core (L : Submodule R R) : Submodule R R where
  carrier := {a | ∀ r : R, a * r ∈ L}
  add_mem' ha hb r := by simpa [add_mul] using L.add_mem (ha r) (hb r)
  zero_mem' r := by simp
  smul_mem' c a ha r := by simpa [smul_eq_mul, mul_assoc] using L.smul_mem c (ha r)

theorem mem_core {L : Submodule R R} {a : R} : a ∈ core L ↔ ∀ r : R, a * r ∈ L := Iff.rfl

theorem TS.core (L : Submodule R R) : TS (core L) := fun x hx r s => by
  simpa [mul_assoc] using hx (r * s)

theorem core_le (L : Submodule R R) : core L ≤ L := fun a ha => by simpa using ha 1

theorem le_core {I L : Submodule R R} (hI : TS I) (h : I ≤ L) : I ≤ core L :=
  fun x hx r => h (hI x hx r)

theorem core_mono {L L' : Submodule R R} (h : L ≤ L') : core L ≤ core L' :=
  fun _ ha r => h (ha r)

/-- **Zorn for two-sided ideals**: above a two-sided `I₀ ≤ H` disjoint from `X` there is a
maximal one. -/
theorem exists_maximal_TS {H X I₀ : Submodule R R} (hI₀ : TS I₀) (hI₀H : I₀ ≤ H)
    (hd : Disjoint I₀ X) :
    ∃ I, I₀ ≤ I ∧ Maximal (fun J : Submodule R R => TS J ∧ J ≤ H ∧ Disjoint J X) I := by
  obtain ⟨I, hI₀I, hmax⟩ :
      ∃ I, I₀ ≤ I ∧ Maximal (· ∈ {J : Submodule R R | TS J ∧ J ≤ H ∧ Disjoint J X}) I := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) I₀ ⟨hI₀, hI₀H, hd⟩
    refine ⟨sSup ch, ⟨TS.sSup_of_directed (fun J hJ => (hchsub hJ).1) ⟨y, hy⟩
      hchain.directedOn, sSup_le fun J hJ => (hchsub hJ).2.1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxS, hxX⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hchsub hJc).2.2.le_bot ⟨hxJ, hxX⟩
  exact ⟨I, hI₀I, hmax⟩

variable (h79 : P_79.left R)
include h79

/-- **Separating disjoint two-sided ideals.**  Over a left FPF ring, if `A ∩ B = 0` then
`r(A) + r(B) = R`, so some `z` acts as the identity on `A` and as zero on `B`. -/
theorem exists_separator {A B : Submodule R R} (hA : TS A) (hB : TS B) (hAB : Disjoint A B) :
    ∃ z : R, (∀ a ∈ A, a * z = a) ∧ ∀ b ∈ B, b * z = 0 := by
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 A B fun r hrA hrB => by
      have := hAB.le_bot ⟨by simpa using hrA 1, by simpa using hrB 1⟩
      exact (Submodule.mem_bot R).mp this
  refine ⟨∑ i, s₂ i * z₂ i, fun a ha => ?_, fun b hb => ?_⟩
  · calc a * ∑ i, s₂ i * z₂ i = a * ∑ i, (s₁ i * z₁ i + s₂ i * z₂ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_add, ← mul_assoc a (s₁ i), h₁ i _ (hA a ha (s₁ i)), zero_add]
      _ = a := by rw [hsum, mul_one]
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, h₂ i _ (hB b hb (s₂ i))]

/-- **A trace element outside `P`.**  If `J` is two-sided and misses `core L`, the faithful module
`R/L ⊕ R/J` has trace `R`; when the left ideal `P ∌ 1` contains every `x` with `J x = 0`, some
`c` with `L c = 0` lies outside `P`. -/
theorem exists_not_mem {L J P : Submodule R R} (hdisj : Disjoint J (core L)) (hP1 : (1 : R) ∉ P)
    (hrann : ∀ x : R, (∀ j ∈ J, j * x = 0) → x ∈ P) :
    ∃ c : R, (∀ l ∈ L, l * c = 0) ∧ c ∉ P := by
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 L J fun r hrL hrJ => by
      have := hdisj.le_bot ⟨by simpa using hrJ 1, hrL⟩
      exact (Submodule.mem_bot R).mp this
  by_contra hcon
  push Not at hcon
  apply hP1
  rw [← hsum]
  refine Submodule.sum_mem _ fun i _ => P.add_mem ?_ ?_
  · exact P.smul_mem (s₁ i) (hcon (z₁ i) (h₁ i))
  · exact P.smul_mem (s₂ i) (hrann _ (h₂ i))

/-- **Two-sided ideals meeting every nonzero two-sided ideal are essential** (left FPF).  With
`D` maximal disjoint from `T`, `core D = 0`, so `1 = ∑ aᵢ cᵢ` with `D cᵢ = 0`; then every `x`
with all `x aᵢ ∈ T + D` lies in `T`, and these `x` form an essential left ideal. -/
theorem isEssential_of_meets {T : Submodule R R} (hT : TS T)
    (hmeet : ∀ J : Submodule R R, TS J → J ≠ ⊥ → T ⊓ J ≠ ⊥) : IsEssential T := by
  classical
  obtain ⟨D, hD⟩ := exists_maximal_disjoint T
  have hcore : core D = ⊥ := by
    by_contra h
    exact hmeet _ (TS.core D) h (hD.1.mono_right (core_le D)).eq_bot
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 D D fun r hr _ => by
      have : r ∈ core D := hr
      rwa [hcore, Submodule.mem_bot] at this
  have hTD := isEssential_sup_of_maximal_disjoint hD
  set N : Submodule R R := Finset.univ.inf fun i =>
    (T ⊔ D).comap (mulR (s₁ i)) ⊓ (T ⊔ D).comap (mulR (s₂ i))
  have hN : IsEssential N := Finset.inf_induction isEssential_top
    (fun _ h₁ _ h₂ => essential_inf h₁ h₂) fun i _ =>
    essential_inf (essential_comap _ hTD) (essential_comap _ hTD)
  refine hN.mono fun x hx => ?_
  have hx' : ∀ i, x * s₁ i ∈ T ⊔ D ∧ x * s₂ i ∈ T ⊔ D := fun i => by
    have := (Finset.inf_le (Finset.mem_univ i) : N ≤ _) hx
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  have key : ∀ (y z : R), y ∈ T ⊔ D → (∀ l ∈ D, l * z = 0) → y * z ∈ T := by
    intro y z hy hz
    obtain ⟨t, ht, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_mul, hz d hd, add_zero]
    exact hT t ht z
  have : x = ∑ i, (x * s₁ i * z₁ i + x * s₂ i * z₂ i) := by
    conv_lhs => rw [← mul_one x, ← hsum]
    rw [Finset.mul_sum]
    simp only [mul_add, mul_assoc]
  rw [this]
  exact Submodule.sum_mem _ fun i _ =>
    T.add_mem (key _ _ (hx' i).1 (h₁ i)) (key _ _ (hx' i).2 (h₂ i))

/-- **Relative version**: if `T ≤ H` are two-sided and `T` meets every nonzero two-sided ideal
inside `H`, then `T` is essential in `H` as a left module. -/
theorem isEssentialIn_of_meets {T H : Submodule R R} (hT : TS T) (hH : TS H) (hTH : T ≤ H)
    (hmeet : ∀ J : Submodule R R, TS J → J ≤ H → J ≠ ⊥ → T ⊓ J ≠ ⊥) : IsEssentialIn T H := by
  obtain ⟨B, -, hB⟩ := exists_maximal_TS (H := ⊤) (X := H) TS.bot le_top (disjoint_bot_left)
  have hBH : Disjoint B H := hB.1.2.2
  have hess : IsEssential (T ⊔ B) := by
    refine isEssential_of_meets h79 (hT.sup hB.1.1) fun J hJ hJ0 => ?_
    by_cases hJB : Disjoint J B
    · have hnot : ¬ Disjoint (J ⊔ B) H := by
        intro hd
        have hle : J ⊔ B ≤ B := hB.2 ⟨hJ.sup hB.1.1, le_top, hd⟩ le_sup_right
        exact hJ0 (hJB.eq_bot_of_le (le_sup_left.trans hle))
      obtain ⟨x, ⟨hxJB, hxH⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (disjoint_iff.not.mp hnot)
      obtain ⟨j, hj, b, hb, rfl⟩ := Submodule.mem_sup.mp hxJB
      obtain ⟨z, hzJ, hzB⟩ := exists_separator h79 hJ hB.1.1 hJB
      have hjH : j ∈ H := by
        have := hH _ hxH z
        rwa [add_mul, hzJ j hj, hzB b hb, add_zero] at this
      have hj0 : j ≠ 0 := by
        rintro rfl
        rw [zero_add] at hx0 hxH
        exact hx0 ((Submodule.mem_bot R).mp (hBH.le_bot ⟨hb, hxH⟩))
      have hJH : J ⊓ H ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨j, ⟨hj, hjH⟩, hj0⟩
      intro hcon
      apply hmeet _ (hJ.inf hH) inf_le_right hJH
      exact le_bot_iff.mp (hcon ▸ inf_le_inf (le_sup_left : T ≤ T ⊔ B) inf_le_left)
    · intro hcon
      apply hJB
      rw [disjoint_iff]
      exact le_bot_iff.mp (hcon ▸ (inf_comm J B ▸ inf_le_inf_right J le_sup_right))
  refine ⟨hTH, fun K hKH hK0 hcon => ?_⟩
  obtain ⟨y, ⟨hyTB, hyK⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hess K hK0)
  obtain ⟨t, ht, b, hb, rfl⟩ := Submodule.mem_sup.mp hyTB
  have hbH : b ∈ H := by
    have : b = (t + b) - t := by abel
    rw [this]; exact H.sub_mem (hKH hyK) (hTH ht)
  have hb0 : b = 0 := (Submodule.mem_bot R).mp (hBH.le_bot ⟨hb, hbH⟩)
  subst hb0
  rw [add_zero] at hyK hy0
  exact hy0 ((Submodule.mem_bot R).mp (hcon ▸ ⟨ht, hyK⟩))

omit h79

/-- Elements killed by a left submodule essential in `J`. For two-sided `J` this is a two-sided
ideal; it contains the right annihilator of `J` and the left singular ideal of `R`. -/
def Zid (J : Submodule R R) (hJ : TS J) : Submodule R R where
  carrier := {x | ∃ L : Submodule R R, IsEssentialIn L J ∧ ∀ l ∈ L, l * x = 0}
  add_mem' := by
    rintro x y ⟨L, hL, hLx⟩ ⟨L', hL', hLy⟩
    exact ⟨L ⊓ L', IsEssentialIn.inf' hL hL', fun l hl => by rw [mul_add, hLx l hl.1, hLy l hl.2, add_zero]⟩
  zero_mem' := ⟨J, ⟨le_rfl, fun K hK h => by rwa [inf_eq_right.mpr hK]⟩, fun l _ => mul_zero l⟩
  smul_mem' := by
    rintro r x ⟨L, hL, hLx⟩
    refine ⟨J ⊓ L.comap (mulR r), IsEssentialIn.comap_of_mapsTo hL (mulR r) fun y hy => ?_,
      fun l hl => ?_⟩
    · simpa using hJ y hy r
    · have : l * r ∈ L := by simpa using hl.2
      simpa [smul_eq_mul, mul_assoc] using hLx _ this

theorem mem_Zid {J : Submodule R R} {hJ : TS J} {x : R} :
    x ∈ Zid J hJ ↔ ∃ L : Submodule R R, IsEssentialIn L J ∧ ∀ l ∈ L, l * x = 0 := Iff.rfl

theorem TS.Zid {J : Submodule R R} (hJ : TS J) : TS (Zid J hJ) := by
  rintro x ⟨L, hL, hLx⟩ r
  exact ⟨L, hL, fun l hl => by rw [← mul_assoc, hLx l hl, zero_mul]⟩

theorem one_not_mem_Zid {J : Submodule R R} (hJ : TS J) (hJ0 : J ≠ ⊥) : (1 : R) ∉ Zid J hJ := by
  rintro ⟨L, hL, hL1⟩
  have hL0 : L = ⊥ := eq_bot_iff.mpr fun l hl => by simpa using hL1 l hl
  exact hJ0 (eq_bot_of_isEssentialIn_bot (hL0 ▸ hL))

theorem mem_Zid_of_rann {J : Submodule R R} (hJ : TS J) {x : R} (hx : ∀ j ∈ J, j * x = 0) :
    x ∈ Zid J hJ := ⟨J, ⟨le_rfl, fun K hK h => by rwa [inf_eq_right.mpr hK]⟩, hx⟩

theorem mem_Zid_of_isEssential {J : Submodule R R} (hJ : TS J) {x : R} {L : Submodule R R}
    (hL : IsEssential L) (hx : ∀ l ∈ L, l * x = 0) : x ∈ Zid J hJ :=
  ⟨J ⊓ L, (isEssentialIn_top_iff.mpr hL).inf_of_le le_top, fun l hl => hx l hl.2⟩

/-- A proper two-sided ideal `Z` lies in a **prime** two-sided ideal containing the Jacobson
radical: the core of a maximal left ideal containing `Z`. -/
theorem exists_prime {Z : Submodule R R} (hZ : TS Z) (h1 : (1 : R) ∉ Z) :
    ∃ P : Submodule R R, TS P ∧ (1 : R) ∉ P ∧ Z ≤ P ∧ Ring.jacobson R ≤ P ∧
      ∀ a b : R, (∀ t : R, a * t * b ∈ P) → a ∈ P ∨ b ∈ P := by
  obtain ⟨M, hM, hZM⟩ := Ideal.exists_le_maximal (Z : Ideal R)
    (fun h => h1 (h ▸ Submodule.mem_top))
  refine ⟨core M, TS.core M, fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h 1)),
    le_core hZ hZM, le_core (fun x hx r => (Ring.jacobson R).mul_mem_right r hx)
      (Ring.jacobson_le_of_isMaximal M), fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ : ∃ s, b * s ∉ M := by
    by_contra h; push Not at h; exact hcon.2 h
  apply hcon.1
  intro r
  obtain ⟨y, i, hi, hyi⟩ := hM.exists_inv hs
  have : a * r = a * (r * y) * b * s + a * r * i := by
    calc a * r = a * r * (y * (b * s) + i) := by rw [hyi, mul_one]
      _ = _ := by simp only [mul_add, mul_assoc]
  rw [this]
  exact M.add_mem (by simpa [mul_assoc] using hab (r * y) s) (M.smul_mem (a * r) hi)

end Ring

end DartLean.FPFSqFree
