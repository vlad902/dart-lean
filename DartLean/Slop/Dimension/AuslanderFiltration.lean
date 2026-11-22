module

public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Modules.CountablyGeneratedModule
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

open CategoryTheory

namespace DartLean

/-! # Auslander's filtration proposition

M. Auslander, *On the dimension of modules and algebras III: Global dimension*, Nagoya Math. J.
**9** (1955) 67–77, Proposition 1, in the form quoted by B. L. Osofsky, *The subscript of `ℵₙ`,
projective dimension, and the vanishing of `lim←⁽ⁿ⁾`*, Bull. Amer. Math. Soc. **80** (1974) 8–26,
p. 11:

> If `A = ⋃_{i ∈ I} A_i` is a well-ordered ascending union of submodules with
> `pd (A_i / ⋃_{j < i} A_j) ≤ n` for all `i`, then `pd A ≤ n`.

Equivalently (Eklof's lemma): the class of modules of projective dimension `< n` is closed under
*transfinite continuous filtrations*.

The form used here fixes the filtration once and for all: a base submodule `B`, a family of
generators `gen : ι → M` indexed by a well-ordered type, and the continuous chain

```
filtrationLT B gen j = B + ⟨gen i : i < j⟩   ≤   filtrationLE B gen j = B + ⟨gen i : i ≤ j⟩ ,
```

whose consecutive quotients are exactly the `filtrationLE / filtrationLT` (together with the base
`B` itself at the bottom).  Continuity at limit stages is automatic with this indexing, which is
why the statement below needs no limit hypothesis.

What **is** proved here is the case the applications need, and in `ZFC`:

* `projective_of_wellOrderedChain` (*Step A*) — a module that is the union of a well-ordered chain
  of submodules, each stage splitting off a **projective** complement over the union of the earlier
  stages, is the internal direct sum of those complements, hence projective.  This is the
  transfinite induction, carried out at the level of the submodule lattice.
* `hasProjectiveDimensionLE_one_of_wellOrderedChain` (*Step B*) — if all the stages `N j` of the
  chain and all the partial unions `⨆ i < j, N i` are projective, then `pd M ≤ 1`: the kernel of
  `⨁ j, N j ↠ M` carries a chain (its pieces "supported in `Set.Iic j`") whose consecutive
  quotients are the `⨆ i < j, N i`, so Step A applies to it.
* `hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective` — the same in the
  `filtrationLT/LE` packaging, and from it
  `hasProjectiveDimensionLT_two_of_countableFiltration(_submodule)`, used for `RING_000142`.

**The general statement** (arbitrary `n`, no projectivity assumption on the stages) **is not
formalized here**, since nothing in this repo needs it; see the note near the end of this file.
-/

universe u

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-! ## Step A: a module filtered by a well-ordered chain with split, projective quotients

The transfinite half of the argument, in the form that is actually needed: if every stage `N j`
of a well-ordered chain of submodules is the direct sum of the union `⨆ i < j, N i` of the
earlier stages and a *projective* complement `C j`, then the whole union `⨆ j, N j` is the
(internal) direct sum of the `C j`, hence projective.

No continuity hypothesis is needed: `⨆ i < j, N i` *is* the union of the earlier stages.
-/

section Chain

variable {P : Type u} [AddCommGroup P] [Module R P]

/-- An element of a supremum of submodules already lies in the supremum of a finite subfamily. -/
theorem exists_finset_mem_biSup {ι : Type*} {p : ι → Submodule R P} {x : P}
    (hx : x ∈ ⨆ i, p i) : ∃ s : Finset ι, x ∈ ⨆ i ∈ s, p i := by
  classical
  have hdir : Directed (· ≤ ·) (fun s : Finset ι ↦ ⨆ i ∈ s, p i) := fun s t ↦
    ⟨s ∪ t, iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl,
      iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl⟩
  have hEq : (⨆ i, p i) = ⨆ s : Finset ι, ⨆ i ∈ s, p i :=
    le_antisymm
      (iSup_le fun i ↦ le_iSup_of_le {i}
        (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl))
      (iSup_le fun _ ↦ iSup₂_le fun i _ ↦ le_iSup p i)
  rw [hEq, Submodule.mem_iSup_of_directed _ hdir] at hx
  exact hx

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]

omit [WellFoundedLT ι] in
/-- The combinatorial core of Auslander's argument: a well-ordered family of complements is
independent.  `X` is disjoint from every finite partial sum of the `C i` as soon as, for each
index `i` occurring in it, either `X` sits below the union of the stages before `i`, or `X` is
disjoint from the whole stage `N i`. -/
theorem disjoint_biSup_of_wellOrderedChain {N C : ι → Submodule R P}
    (hCN : ∀ j, C j ≤ N j) (hTN : ∀ j, (⨆ i < j, N i) ≤ N j)
    (hCd : ∀ j, Disjoint (⨆ i < j, N i) (C j)) (X : Submodule R P) :
    ∀ s : Finset ι, (∀ i ∈ s, X ≤ (⨆ l < i, N l) ∨ Disjoint X (N i)) →
      Disjoint X (⨆ i ∈ s, C i) := by
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    set k := s.max' hne with hkdef
    have hks : k ∈ s := s.max'_mem hne
    set A : Submodule R P := ⨆ i ∈ s.erase k, C i with hAdef
    have hAT : A ≤ ⨆ l < k, N l := by
      refine iSup₂_le fun i hi ↦ ?_
      have hik : i < k :=
        lt_of_le_of_ne (s.le_max' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
      exact (hCN i).trans (le_iSup₂_of_le i hik le_rfl)
    have hdec : (⨆ i ∈ s, C i) = A ⊔ C k := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
        (sup_le (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_of_mem_erase hi) le_rfl)
          (le_iSup₂_of_le k hks le_rfl))
      by_cases h : i = k
      · exact h ▸ le_sup_right
      · exact le_sup_of_le_left (le_iSup₂_of_le i (Finset.mem_erase.mpr ⟨h, hi⟩) le_rfl)
    rw [hdec]
    rcases hs k hks with hXT | hXN
    · have hIH : Disjoint X A :=
        ih _ (Finset.erase_ssubset hks) fun i hi ↦ hs i (Finset.mem_of_mem_erase hi)
      have h2 : (A ⊔ C k) ⊓ (⨆ l < k, N l) = A := by
        rw [sup_inf_assoc_of_le _ hAT, disjoint_iff.mp (hCd k).symm, sup_bot_eq]
      have h3 : X ⊓ (A ⊔ C k) ≤ A := by
        refine (inf_le_inf_right _ hXT).trans ?_
        rw [inf_comm, h2]
      exact disjoint_iff_inf_le.mpr
        ((le_inf inf_le_left h3).trans (disjoint_iff_inf_le.mp hIH))
    · exact hXN.mono_right (sup_le (hAT.trans (hTN k)) (hCN k))

/-- **Step A of Auslander's filtration proposition.**  If every stage of a well-ordered chain of
submodules splits off a projective complement over the union of the earlier stages, then the union
of the whole chain is projective (it is the internal direct sum of the complements). -/
theorem projective_of_wellOrderedChain (N : ι → Submodule R P)
    (hsplit : ∀ j : ι, ∃ C : Submodule R P, Module.Projective R C ∧
      Disjoint (⨆ i < j, N i) C ∧ (⨆ i < j, N i) ⊔ C = N j) :
    Module.Projective R (⨆ j, N j : Submodule R P) := by
  classical
  choose C hCproj hCd hCsup using hsplit
  have hCN : ∀ j, C j ≤ N j := fun j ↦ (hCsup j) ▸ le_sup_right
  have hTN : ∀ j, (⨆ i < j, N i) ≤ N j := fun j ↦ (hCsup j) ▸ le_sup_left
  -- the complements already span the chain
  have hNC : ∀ j, N j ≤ ⨆ k, C k := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ihj =>
      rw [← hCsup j]
      exact sup_le (iSup₂_le fun i hi ↦ ihj i hi) (le_iSup C j)
  have hsup : (⨆ j, N j) = ⨆ j, C j :=
    le_antisymm (iSup_le hNC) (iSup_le fun j ↦ (hCN j).trans (le_iSup N j))
  -- and they are independent
  have hind : iSupIndep C := by
    rw [iSupIndep_def]
    intro j
    refine Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
    obtain ⟨s, hs⟩ := exists_finset_mem_biSup hx'
    have hle : (⨆ i ∈ s, ⨆ _ : i ≠ j, C i) ≤ ⨆ i ∈ s.erase j, C i := by
      refine iSup₂_le fun i hi ↦ iSup_le fun hij ↦ ?_
      exact le_iSup₂_of_le i (Finset.mem_erase.mpr ⟨hij, hi⟩) le_rfl
    refine Submodule.disjoint_def.mp
      (disjoint_biSup_of_wellOrderedChain hCN hTN hCd (C j) (s.erase j) ?_) x hx (hle hs)
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inr (((hCd j).symm).mono_right (le_iSup₂_of_le i h le_rfl))
    · exact Or.inl ((hCN j).trans (le_iSup₂_of_le j h le_rfl))
  -- so the chain is the internal direct sum of the complements
  have hproj : Module.Projective R (Π₀ i, (C i : Type u)) :=
    inferInstanceAs (Module.Projective R (DirectSum ι fun i ↦ (C i : Type u)))
  have e : (Π₀ i, (C i : Type u)) ≃ₗ[R] (⨆ j, N j : Submodule R P) :=
    (LinearEquiv.ofInjective _ hind.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ ((Submodule.iSup_eq_range_dfinsupp_lsum C).symm.trans hsup.symm))
  exact projective_of_linearEquiv (R := R) e

/-- If the image of a submodule `X` under a linear map `f` is projective, then `X` splits as the
direct sum of `X ⊓ ker f` and a complement isomorphic to `f '' X`. -/
theorem exists_compl_of_projective_map {P : Type u} [AddCommGroup P] [Module R P]
    {M' : Type u} [AddCommGroup M'] [Module R M'] (f : P →ₗ[R] M') (X : Submodule R P)
    (hproj : Module.Projective R (Submodule.map f X)) :
    ∃ C : Submodule R P, Module.Projective R C ∧
      Disjoint (X ⊓ LinearMap.ker f) C ∧ (X ⊓ LinearMap.ker f) ⊔ C = X := by
  have := hproj
  set Q : Submodule R M' := Submodule.map f X with hQ
  set g : (X : Type u) →ₗ[R] (Q : Type u) :=
    (f ∘ₗ X.subtype).codRestrict Q (fun x ↦ Submodule.mem_map_of_mem x.property) with hg
  have hgcoe : ∀ u : (X : Type u), ((g u : (Q : Type u)) : M') = f (u : P) := fun _ ↦ rfl
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hgsurj
  have hgs : ∀ q, g (s q) = q := fun q ↦ LinearMap.congr_fun hs q
  have hsinj : Function.Injective s := Function.LeftInverse.injective hgs
  refine ⟨Submodule.map X.subtype (LinearMap.range s), ?_, ?_, ?_⟩
  · exact projective_of_linearEquiv (R := R)
      ((LinearEquiv.ofInjective s hsinj).trans
        (Submodule.equivMapOfInjective X.subtype X.injective_subtype _))
  · refine Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hx'
    obtain ⟨q, rfl⟩ := hu
    have hq : (q : M') = 0 := by
      rw [← hgs q, hgcoe]
      exact hx.2
    have : q = 0 := Subtype.ext hq
    rw [this, map_zero]
    rfl
  · refine le_antisymm (sup_le inf_le_left ?_) fun x hx ↦ ?_
    · rintro _ ⟨u, -, rfl⟩
      exact u.property
    · set u : (X : Type u) := ⟨x, hx⟩ with hu
      have hw : ((u - s (g u) : (X : Type u)) : P) ∈ X ⊓ LinearMap.ker f := by
        refine ⟨(u - s (g u)).property, ?_⟩
        have : g (u - s (g u)) = 0 := by rw [map_sub, hgs]; simp
        have h2 := hgcoe (u - s (g u))
        rw [this] at h2
        exact h2.symm.trans rfl
      have hv : ((s (g u) : (X : Type u)) : P) ∈ Submodule.map X.subtype (LinearMap.range s) :=
        ⟨s (g u), ⟨g u, rfl⟩, rfl⟩
      have : x = ((u - s (g u) : (X : Type u)) : P) + ((s (g u) : (X : Type u)) : P) := by
        push_cast
        abel
      rw [this]
      exact Submodule.add_mem_sup hw hv

end Chain

/-! ## Step B: from a chain of projectives to projective dimension `≤ 1`

Given a well-ordered chain `N` of *projective* submodules of `M` whose union is `M` and whose
partial unions `⨆ i < j, N i` are projective as well, the canonical surjection
`⨁ j, N j ↠ M` has projective kernel (by Step A, applied to the chain of the "supported in
`Iic j`" pieces of the kernel), so `pd M ≤ 1`.
-/

section StepB

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- The submodule of `⨁ j, N j` of elements supported in `t`. -/
def dsSuppOn (N : ι → Submodule R M) (t : Set ι) :
    Submodule R (DirectSum ι fun j ↦ (N j : Type u)) where
  carrier := {x | ∀ i ∉ t, x i = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro r a ha i hi; rw [DFinsupp.smul_apply, ha i hi, smul_zero]

omit [LinearOrder ι] [WellFoundedLT ι] in
theorem mem_suppOn {N : ι → Submodule R M} {t : Set ι}
    {x : DirectSum ι fun j ↦ (N j : Type u)} : x ∈ dsSuppOn N t ↔ ∀ i ∉ t, x i = 0 := Iff.rfl

omit [LinearOrder ι] [WellFoundedLT ι] in
theorem suppOn_mono (N : ι → Submodule R M) {t t' : Set ι} (h : t ⊆ t') :
    dsSuppOn N t ≤ dsSuppOn N t' := fun _ hx i hi ↦ hx i fun h' ↦ hi (h h')

omit [WellFoundedLT ι] in
/-- A nonzero element supported in `t` is supported in `Set.Iic k` for some `k ∈ t`. -/
theorem exists_mem_suppOn_Iic {N : ι → Submodule R M} {t : Set ι}
    {x : DirectSum ι fun j ↦ (N j : Type u)} (hx : x ∈ dsSuppOn N t) (hne : x ≠ 0) :
    ∃ k ∈ t, x ∈ dsSuppOn N (Set.Iic k) := by
  classical
  have hsupp : x.support.Nonempty :=
    Finset.nonempty_of_ne_empty fun h ↦ hne (DFinsupp.support_eq_empty.mp h)
  refine ⟨x.support.max' hsupp, ?_, ?_⟩
  · by_contra hk
    exact DFinsupp.mem_support_iff.mp (x.support.max'_mem hsupp) (hx _ hk)
  · intro i hi
    by_contra hxi
    exact hi (x.support.le_max' i (DFinsupp.mem_support_iff.mpr hxi))

omit [WellFoundedLT ι] in
/-- The sum map sends elements supported in `t` into `⨆ i ∈ t, N i`. -/
theorem map_coeLinearMap_suppOn_le (N : ι → Submodule R M) (t : Set ι) :
    Submodule.map (DirectSum.coeLinearMap N) (dsSuppOn N t) ≤ ⨆ i ∈ t, N i := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hit : i ∈ t := by
    by_contra h
    exact DFinsupp.mem_support_iff.mp hi (hx i h)
  have hle : N i ≤ ⨆ i ∈ t, N i := le_iSup₂_of_le i hit le_rfl
  exact hle (x i).property

variable (N : ι → Submodule R M)

/-- The `j`-th coordinate of the direct sum, viewed inside `M`. -/
def dsCoord (j : ι) : (DirectSum ι fun k ↦ (N k : Type u)) →ₗ[R] M :=
  (N j).subtype ∘ₗ DFinsupp.lapply j

omit [LinearOrder ι] [WellFoundedLT ι] in
@[simp] theorem coord_apply (j : ι) (x : DirectSum ι fun k ↦ (N k : Type u)) :
    dsCoord N j x = (x j : M) := rfl

/-- The kernel of the sum map, intersected with "supported in `Set.Iic j`". -/
def kerStage (j : ι) : Submodule R (DirectSum ι fun k ↦ (N k : Type u)) :=
  LinearMap.ker (DirectSum.coeLinearMap N) ⊓ dsSuppOn N (Set.Iic j)

omit [WellFoundedLT ι] in
theorem iSup_kerStage :
    (⨆ j, kerStage N j) = LinearMap.ker (DirectSum.coeLinearMap N) := by
  refine le_antisymm (iSup_le fun j ↦ inf_le_left) fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hne
  · exact zero_mem _
  obtain ⟨k, -, hk⟩ :=
    exists_mem_suppOn_Iic (N := N) (t := Set.univ) (fun i hi ↦ absurd (Set.mem_univ i) hi) hne
  exact le_iSup (fun j ↦ kerStage N j) k ⟨hx, hk⟩

omit [WellFoundedLT ι] in
theorem biSup_kerStage (j : ι) :
    (⨆ i < j, kerStage N i) =
      LinearMap.ker (DirectSum.coeLinearMap N) ⊓ dsSuppOn N (Set.Iio j) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ le_inf inf_le_left
    (inf_le_right.trans (suppOn_mono N fun l hl ↦ lt_of_le_of_lt hl hi))) fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hne
  · exact zero_mem _
  obtain ⟨k, hk, hk'⟩ := exists_mem_suppOn_Iic hx.2 hne
  have hle : kerStage N k ≤ ⨆ i < j, kerStage N i := le_iSup₂_of_le k hk le_rfl
  exact hle ⟨hx.1, hk'⟩

omit [WellFoundedLT ι] in
theorem mem_kerStage {j : ι} {x : DirectSum ι fun k ↦ (N k : Type u)} :
    x ∈ kerStage N j ↔ DirectSum.coeLinearMap N x = 0 ∧ ∀ i ∉ Set.Iic j, x i = 0 := Iff.rfl

omit [WellFoundedLT ι] in
theorem kerStage_inf_ker_coord (j : ι) :
    kerStage N j ⊓ LinearMap.ker (dsCoord N j) =
      LinearMap.ker (DirectSum.coeLinearMap N) ⊓ dsSuppOn N (Set.Iio j) := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_kerStage, mem_suppOn, coord_apply,
    Set.mem_Iic, Set.mem_Iio]
  constructor
  · rintro ⟨⟨hk, hs⟩, hj⟩
    refine ⟨hk, fun i hi ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact Subtype.ext hj
    · exact hs i fun h ↦ hi (lt_of_le_of_ne h hij)
  · rintro ⟨hk, hs⟩
    exact ⟨⟨hk, fun i hi ↦ hs i fun h ↦ hi h.le⟩, congrArg Subtype.val (hs j (lt_irrefl j))⟩

omit [WellFoundedLT ι] in
/-- The `j`-th coordinate maps the `j`-th stage of the kernel **onto** the union of the earlier
stages of the chain. -/
theorem map_coord_kerStage (hmono : Monotone N) (j : ι) :
    Submodule.map (dsCoord N j) (kerStage N j) = ⨆ i < j, N i := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, kerStage, Submodule.mem_inf, LinearMap.mem_ker] at hx
    have hysupp : x - DirectSum.lof R ι (fun k ↦ (N k : Type u)) j (x j) ∈
        dsSuppOn N (Set.Iio j) := by
      intro i hi
      rcases eq_or_ne i j with rfl | hij
      · rw [DFinsupp.sub_apply, DirectSum.lof_apply, sub_self]
      · have h1 : x i = 0 := hx.2 i fun h ↦ hi (lt_of_le_of_ne h hij)
        have h2 : (DirectSum.lof R ι (fun k ↦ (N k : Type u)) j (x j)) i = 0 := by
          rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ hij
        rw [DFinsupp.sub_apply, h1, h2, sub_zero]
    have hmem : DirectSum.coeLinearMap N
        (x - DirectSum.lof R ι (fun k ↦ (N k : Type u)) j (x j)) ∈ ⨆ i < j, N i := by
      have := map_coeLinearMap_suppOn_le N (Set.Iio j) (Submodule.mem_map_of_mem hysupp)
      simpa only [Set.mem_Iio] using this
    rw [map_sub, hx.1, DirectSum.coeLinearMap_lof, zero_sub] at hmem
    simpa using neg_mem hmem
  · refine iSup₂_le fun i hij y hy ↦ ?_
    refine ⟨DirectSum.lof R ι (fun k ↦ (N k : Type u)) j ⟨y, hmono hij.le hy⟩ -
      DirectSum.lof R ι (fun k ↦ (N k : Type u)) i ⟨y, hy⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [map_sub, DirectSum.coeLinearMap_lof]
    · intro l hl
      have hlj : l ≠ j := fun h ↦ hl (h ▸ le_rfl)
      have hli : l ≠ i := fun h ↦ hl (h ▸ hij.le)
      have h1 : (DirectSum.lof R ι (fun k ↦ (N k : Type u)) j ⟨y, hmono hij.le hy⟩) l = 0 := by
        rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ hlj
      have h2 : (DirectSum.lof R ι (fun k ↦ (N k : Type u)) i ⟨y, hy⟩) l = 0 := by
        rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ hli
      simp [h1, h2]
    · have h2 : (DirectSum.lof R ι (fun k ↦ (N k : Type u)) i ⟨y, hy⟩) j = 0 := by
        rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne _ _ _ (ne_of_gt hij)
      change ((((DirectSum.lof R ι (fun k ↦ (N k : Type u)) j ⟨y, hmono hij.le hy⟩ -
        DirectSum.lof R ι (fun k ↦ (N k : Type u)) i ⟨y, hy⟩) j) : (N j : Type u)) : M) = y
      rw [DFinsupp.sub_apply, DirectSum.lof_apply, h2]
      simp

/-- **The kernel of `⨁ j, N j ↠ M` is projective.** -/
theorem projective_ker_coeLinearMap (hmono : Monotone N)
    (hLproj : ∀ j : ι, Module.Projective R (⨆ i < j, N i : Submodule R M)) :
    Module.Projective R (LinearMap.ker (DirectSum.coeLinearMap N)) := by
  have hkey := projective_of_wellOrderedChain (kerStage N) ?_
  · rwa [iSup_kerStage] at hkey
  · intro j
    obtain ⟨C, hCproj, hCd, hCsup⟩ :=
      exists_compl_of_projective_map (dsCoord N j) (kerStage N j)
        (by rw [map_coord_kerStage N hmono j]; exact hLproj j)
    rw [kerStage_inf_ker_coord] at hCd hCsup
    exact ⟨C, hCproj, by rwa [biSup_kerStage], by rwa [biSup_kerStage]⟩

/-- **Auslander's filtration proposition for `pd ≤ 1`.**  A module that is the union of a
well-ordered chain of projective submodules whose partial unions are projective has projective
dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_of_wellOrderedChain (hmono : Monotone N)
    (htop : (⨆ j, N j) = ⊤)
    (hNproj : ∀ j : ι, Module.Projective R (N j))
    (hLproj : ∀ j : ι, Module.Projective R (⨆ i < j, N i : Submodule R M)) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have : ∀ j : ι, Module.Projective R (N j : Type u) := hNproj
  have : Module.Projective R (LinearMap.ker (DirectSum.coeLinearMap N)) :=
    projective_ker_coeLinearMap N hmono hLproj
  have hsurj : Function.Surjective (DirectSum.coeLinearMap N) :=
    LinearMap.range_eq_top.mp (by rw [DirectSum.range_coeLinearMap, htop])
  have hex : Function.Exact (LinearMap.ker (DirectSum.coeLinearMap N)).subtype
      (DirectSum.coeLinearMap N) := LinearMap.exact_subtype_ker_map _
  exact hasProjectiveDimensionLE_one_of_exact (R := R)
    (K := (LinearMap.ker (DirectSum.coeLinearMap N) : Type u))
    (P := (DirectSum ι fun j ↦ (N j : Type u))) (M := M)
    (LinearMap.ker (DirectSum.coeLinearMap N)).subtype (DirectSum.coeLinearMap N)
    hex (LinearMap.ker (DirectSum.coeLinearMap N)).injective_subtype hsurj

end StepB


/-- The zero submodule is projective. -/
theorem projective_bot : Module.Projective R (⊥ : Submodule R M) := by
  have hsub : Subsingleton ((⊥ : Submodule R M) : Type u) :=
    ⟨fun a b ↦ Subtype.ext ((Submodule.mem_bot R).mp a.property |>.trans
      ((Submodule.mem_bot R).mp b.property).symm)⟩
  have : Module.Free R ((⊥ : Submodule R M) : Type u) := Module.Free.of_subsingleton R _
  infer_instance

section Filtration

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- The `j`-th stage of the filtration of `M` attached to a base `B` and a well-ordered family of
generators: `B` together with the generators *strictly below* `j`. -/
def filtrationLT (B : Submodule R M) (gen : ι → M) (j : ι) : Submodule R M :=
  B ⊔ Submodule.span R (gen '' Set.Iio j)

/-- `B` together with the generators `≤ j`; the immediate successor of `filtrationLT B gen j`. -/
def filtrationLE (B : Submodule R M) (gen : ι → M) (j : ι) : Submodule R M :=
  B ⊔ Submodule.span R (gen '' Set.Iic j)

omit [WellFoundedLT ι] in
theorem filtrationLT_le_filtrationLE (B : Submodule R M) (gen : ι → M) (j : ι) :
    filtrationLT B gen j ≤ filtrationLE B gen j :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono Set.Iio_subset_Iic_self)) _

/-- The consecutive quotient of the filtration at stage `j`. -/
abbrev filtrationQuot (B : Submodule R M) (gen : ι → M) (j : ι) : Type u :=
  (filtrationLE B gen j) ⧸
    Submodule.comap (filtrationLE B gen j).subtype (filtrationLT B gen j)

omit [WellFoundedLT ι] in
/-- Below a stage `j` with a predecessor, the union of the earlier stages of the filtration is
exactly `filtrationLT B gen j`.  (At a minimal `j` the union is `⊥`, while `filtrationLT` is `B`.)
-/
theorem biSup_filtrationLE (B : Submodule R M) (gen : ι → M) {j : ι}
    (hj : (Set.Iio j).Nonempty) :
    (⨆ i < j, filtrationLE B gen i) = filtrationLT B gen j := by
  obtain ⟨i₀, hi₀⟩ := hj
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le ?_ ?_)
  · exact sup_le_sup_left
      (Submodule.span_mono (Set.image_mono fun l hl ↦ lt_of_le_of_lt hl hi)) _
  · exact le_iSup₂_of_le i₀ hi₀ le_sup_left
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    have h1 : filtrationLE B gen i ≤ ⨆ i < j, filtrationLE B gen i := le_iSup₂_of_le i hi le_rfl
    exact h1 (Submodule.mem_sup_right (Submodule.subset_span ⟨i, le_rfl, rfl⟩))

/-- **Auslander's filtration proposition, the projective case** — the form actually used here.
If the base `B` and every stage `filtrationLT B gen j`, `filtrationLE B gen j` of the filtration is
projective, then `pd M ≤ 1`.

The consecutive quotients `filtrationQuot B gen j` are then quotients of one projective module by
another, so have projective dimension `≤ 1`; this is the `n = 2` case of
`hasProjectiveDimensionLT_of_wellOrderedFiltration` under the (mild, and in practice automatic)
extra assumption that the filtration stages themselves are projective. -/
theorem hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective
    (B : Submodule R M) (gen : ι → M)
    (hspan : B ⊔ Submodule.span R (Set.range gen) = ⊤)
    (hB : Module.Projective R B)
    (hLE : ∀ j : ι, Module.Projective R (filtrationLE B gen j))
    (hLT : ∀ j : ι, Module.Projective R (filtrationLT B gen j)) :
    HasProjectiveDimensionLT (ModuleCat.of R M) 2 := by
  have := hB
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hBtop : B = ⊤ := by
      rw [show Submodule.span R (Set.range gen) = ⊥ by
        rw [Set.range_eq_empty gen, Submodule.span_empty], sup_bot_eq] at hspan
      exact hspan
    have : Module.Projective R M := projective_of_linearEquiv (R := R)
      ((LinearEquiv.ofEq _ _ hBtop).trans Submodule.topEquiv)
    exact hasProjectiveDimensionLE_one_of_projective (R := R) M
  · have hmono : Monotone (filtrationLE B gen) := fun a b hab ↦
      sup_le_sup_left (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hab))) _
    have htop : (⨆ j, filtrationLE B gen j) = ⊤ := by
      obtain ⟨j₀⟩ := hι
      refine le_antisymm le_top ?_
      rw [← hspan]
      refine sup_le (le_iSup_of_le j₀ le_sup_left) (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      have h1 : filtrationLE B gen i ≤ ⨆ j, filtrationLE B gen j := le_iSup _ i
      exact h1 (Submodule.mem_sup_right (Submodule.subset_span ⟨i, le_rfl, rfl⟩))
    have hLproj : ∀ j : ι, Module.Projective R (⨆ i < j, filtrationLE B gen i :
        Submodule R M) := by
      intro j
      rcases Set.eq_empty_or_nonempty (Set.Iio j) with he | hne
      · have hno : ∀ i : ι, ¬ i < j := fun i hi ↦ (Set.eq_empty_iff_forall_notMem.mp he) i hi
        have hbot : (⨆ i < j, filtrationLE B gen i) = ⊥ :=
          le_antisymm (iSup₂_le fun i hi ↦ absurd hi (hno i)) bot_le
        rw [hbot]
        exact projective_bot
      · rw [biSup_filtrationLE B gen hne]
        exact hLT j
    exact hasProjectiveDimensionLE_one_of_wellOrderedChain (filtrationLE B gen) hmono htop
      hLE hLproj

/-! ### Auslander's filtration proposition, general form — not stated

**Auslander's filtration proposition** (Nagoya Math. J. **9** (1955) 67–77; Osofsky, Bull. Amer.
Math. Soc. **80** (1974), p. 11), also known as *Eklof's lemma*, says: the projective dimension of
a module carrying a continuous well-ordered filtration is bounded by the projective dimensions of
the base and of the consecutive quotients, for arbitrary `n` and with **no** projectivity
assumption on the filtration stages.

That general statement is deliberately **not formalized here**. Every consumer in this repo only
ever needs the `n = 2` case under the extra (mild, and in practice automatic) hypothesis that the
filtration stages themselves are projective — `hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective`
above, which *is* proved, in `ZFC`. Formalizing the fully general statement would need
choosing projective covers at each stage and redoing the kernel analysis by induction on `n`; since
nothing here needs it, it was dropped. -/

/-! ## The `ℵ₁`-generated case over a ring whose countably generated submodules are projective

This is Osofsky's *Corollary 3* (*op. cit.*, p. 12) at `k = 0`, `n = 1`: if `M` is generated by
`ℵ₁` elements and every countably generated submodule of `M` is projective, then `pd M ≤ 1`.
"Generated by `ℵ₁` elements" is expressed as "generated by a well-ordered family all of whose
initial segments are countable", which is what a generating family of size `ℵ₁` provides (index it
by `ω₁`) and which is what the filtration argument actually uses. -/

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- Every stage of a filtration with countable index-segments and countably generated base is
countably generated. -/
theorem isCountablyGenerated_sup_span_image {B : Submodule R M} (gen : ι → M)
    (hB : IsCountablyGenerated R B) {t : Set ι} (ht : t.Countable) :
    IsCountablyGenerated R (B ⊔ Submodule.span R (gen '' t) : Submodule R M) := by
  obtain ⟨s, hs, hsB⟩ := (isCountablyGenerated_submodule_iff B).mp hB
  refine (isCountablyGenerated_submodule_iff _).mpr
    ⟨s ∪ gen '' t, hs.union (ht.image gen), ?_⟩
  rw [Submodule.span_union, hsB]

/-- **Auslander's bound, `k = 0`, `n = 1`.**  If `M` is generated by a base `B` together with a
well-ordered family of generators all of whose initial segments are countable, `B` is countably
generated, and every countably generated submodule of `M` is projective, then `pd M ≤ 1`. -/
theorem hasProjectiveDimensionLT_two_of_countableFiltration
    (B : Submodule R M) (gen : ι → M)
    (hspan : B ⊔ Submodule.span R (Set.range gen) = ⊤)
    (hcount : ∀ j : ι, (Set.Iic j).Countable)
    (hB : IsCountablyGenerated R B)
    (hproj : ∀ N : Submodule R M, IsCountablyGenerated R N → Module.Projective R N) :
    HasProjectiveDimensionLT (ModuleCat.of R M) 2 :=
  hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective B gen hspan (hproj B hB)
    (fun j ↦ hproj _ (isCountablyGenerated_sup_span_image gen hB (hcount j)))
    (fun j ↦ hproj _ (isCountablyGenerated_sup_span_image gen hB
      ((hcount j).mono Set.Iio_subset_Iic_self)))

/-- The same, for a submodule `K ≤ M` filtered inside `M`: this is the form in which the
Kaplansky ideal of `RING_000142` is handled, where `M` is the ring itself and the countably
generated submodules are the countably generated left ideals. -/
theorem hasProjectiveDimensionLT_two_of_countableFiltration_submodule
    (K B : Submodule R M) (hBK : B ≤ K) (gen : ι → M) (hgen : ∀ j, gen j ∈ K)
    (hspan : B ⊔ Submodule.span R (Set.range gen) = K)
    (hcount : ∀ j : ι, (Set.Iic j).Countable)
    (hB : IsCountablyGenerated R B)
    (hproj : ∀ N : Submodule R M, IsCountablyGenerated R N → Module.Projective R N) :
    HasProjectiveDimensionLT (ModuleCat.of R K) 2 := by
  classical
  refine hasProjectiveDimensionLT_two_of_countableFiltration
    (Submodule.comap K.subtype B) (fun j => ⟨gen j, hgen j⟩) ?_ hcount ?_ ?_
  · refine Submodule.map_injective_of_injective K.injective_subtype ?_
    rw [Submodule.map_sup, Submodule.map_span, Submodule.map_top, K.range_subtype,
      Submodule.map_comap_subtype, inf_eq_right.mpr hBK]
    have himg : (⇑K.subtype '' Set.range fun j => (⟨gen j, hgen j⟩ : ↥K)) = Set.range gen := by
      ext x
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨gen j, hgen j⟩, ⟨j, rfl⟩, rfl⟩
    rw [himg]
    exact hspan
  · exact hB.of_linearEquiv (Submodule.comapSubtypeEquivOfLe hBK).symm
  · intro N hN
    have hmap : IsCountablyGenerated R (Submodule.map K.subtype N) :=
      hN.of_linearEquiv (Submodule.equivMapOfInjective K.subtype K.injective_subtype N)
    have := hproj _ hmap
    exact projective_of_linearEquiv (R := R)
      (Submodule.equivMapOfInjective K.subtype K.injective_subtype N).symm

end Filtration

/-! ## `ω₁` as an index type

`Ordinal.ToType ω₁` is a well-ordered type of cardinality `ℵ₁` all of whose initial segments are
countable; it is the index type along which an `ℵ₁`-generated module is filtered. -/

open scoped Ordinal in
instance uncountable_toType_omega1 : Uncountable (Ordinal.ToType ω₁) := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

open scoped Ordinal in
/-- Every initial segment of `ω₁` is countable. -/
theorem countable_Iic_toType_omega1 (j : Ordinal.ToType ω₁) : (Set.Iic j).Countable := by
  have hj : Ordinal.typein (α := Ordinal.ToType ω₁) (· < ·) j < ω₁ := Ordinal.typein_lt_self j
  have h1 : (Set.Iic (Ordinal.typein (α := Ordinal.ToType ω₁) (· < ·) j)).Countable := by
    rw [← Set.Iio_union_right]
    exact (Cardinal.countable_Iio_of_lt_omega_one hj).union (Set.countable_singleton _)
  refine Set.Countable.mono ?_
    (h1.preimage (f := Ordinal.typein (α := Ordinal.ToType ω₁) (· < ·)) (by
      intro a b hab
      exact (Ordinal.typein (α := Ordinal.ToType ω₁) (· < ·)).injective hab))
  intro x hx
  simp only [Set.mem_preimage, Set.mem_Iic] at hx ⊢
  rw [← not_lt]
  intro hlt
  exact absurd (Ordinal.typein_lt_typein (α := Ordinal.ToType ω₁) (· < ·) |>.mp hlt) (not_lt.mpr hx)

end DartLean
