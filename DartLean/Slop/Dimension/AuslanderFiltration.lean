module

public import DartLean.Slop.Dimension.ProjectiveDimensionChangeOfRings
public import DartLean.Slop.Dimension.AlephIndex
public import DartLean.Slop.Modules.CountablyGeneratedModule

@[expose] public section

open CategoryTheory Cardinal

namespace DartLean

/-! # Auslander's filtration lemma and the `ℵ_n`-generated bound

M. Auslander, *On the dimension of modules and algebras III: Global dimension*, Nagoya Math. J.
**9** (1955) 67–77, as quoted by B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya
Math. J. **32** (1968) 315–322, Proposition 0.1 and Corollary 0.3, and by Osofsky, *The subscript
of `ℵₙ`, projective dimension, and the vanishing of `lim←⁽ⁿ⁾`*, Bull. Amer. Math. Soc. **80**
(1974) 8–26, pp. 11–12 (also known as Eklof's lemma):

* `projective_of_wellOrderedChain` (*Step A*): a union of a well-ordered chain of submodules, each
  stage splitting off a projective complement over the union of the earlier stages, is the
  internal direct sum of the complements, hence projective.
* `AuslanderChain.hasProjectiveDimensionLT_iSup_of_chain` (Proposition 0.1): if
  `N : ι → Submodule R M` is a monotone family over a well-order and every consecutive quotient
  `chainQuot N j = N j / ⨆ i < j, N i` has `pd < n + 1`, then `pd (⨆ j, N j) < n + 1`.
  Induction on `n`: the base case is Step A; the step builds the free cover
  `(Σ j, N j) →₀ R ↠ ⨆ N` whose kernel is filtered by its "supported in `≤ j`" parts, with
  consecutive quotients the syzygies of the `chainQuot N j`.
* `AuslanderChain.hasProjectiveDimensionLT_iSup_of_chain_succ` (Corollary 0.3): if all `N j` and
  all partial unions `⨆ i < j, N i` have `pd < n + 1`, then `pd (⨆ j, N j) < n + 2`.  Its case
  `n = 0` is `hasProjectiveDimensionLE_one_of_wellOrderedChain`, packaged along a filtration
  `filtrationLT B gen j = B + ⟨gen i : i < j⟩ ≤ filtrationLE B gen j = B + ⟨gen i : i ≤ j⟩` as
  `hasProjectiveDimensionLT_two_of_wellOrderedFiltration_of_projective` and
  `hasProjectiveDimensionLT_two_of_countableFiltration(_submodule)` (used for `RING_000142`).
* `AuslanderChain.hasProjectiveDimensionLT_span_of_closed` (the cardinal induction behind Osofsky's
  Theorem 1.3, and Auslander's Corollary 3 in Osofsky 1974, p. 12): given a finitary closure
  operation `c` (each `c t` countable) and a set `S` such that the span of every countable
  `c`-closed subset of `S` is projective, the span of every `c`-closed subset of `S` of cardinality
  `≤ ℵ_ n` has `pd < n + 1`.  With `c = ∅`
  (`AuslanderChain.hasProjectiveDimensionLT_span_of_mk_le_aleph`): if spans of countable subsets of
  `S` are projective then spans of `≤ ℵ_ n`-element subsets have `pd ≤ n`.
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

end Chain

/-- The zero submodule is projective. -/
theorem projective_bot : Module.Projective R (⊥ : Submodule R M) := by
  have hsub : Subsingleton ((⊥ : Submodule R M) : Type u) :=
    ⟨fun a b ↦ Subtype.ext ((Submodule.mem_bot R).mp a.property |>.trans
      ((Submodule.mem_bot R).mp b.property).symm)⟩
  have : Module.Free R ((⊥ : Submodule R M) : Type u) := Module.Free.of_subsingleton R _
  infer_instance

namespace AuslanderChain

open ProjChangeOfRings

/-! ## Proposition 0.1 -/

section Chain

variable {ι : Type u} [LinearOrder ι]

/-- The union of the stages strictly below `j`. -/
abbrev below {M : Type u} [AddCommGroup M] [Module R M] (N : ι → Submodule R M) (j : ι) :
    Submodule R M :=
  ⨆ i < j, N i

/-- The consecutive quotient `N j / ⨆ i < j, N i`. -/
abbrev chainQuot {M : Type u} [AddCommGroup M] [Module R M] (N : ι → Submodule R M) (j : ι) :
    Type u :=
  N j ⧸ (below N j).comap (N j).subtype

theorem below_le {M : Type u} [AddCommGroup M] [Module R M] {N : ι → Submodule R M}
    (hmono : Monotone N) (j : ι) : below N j ≤ N j :=
  iSup₂_le fun _ hi ↦ hmono hi.le

/-- **Base case**: a chain with projective consecutive quotients has projective union. -/
theorem projective_iSup_of_chain [WellFoundedLT ι] {M : Type u} [AddCommGroup M] [Module R M]
    (N : ι → Submodule R M) (hmono : Monotone N)
    (hQ : ∀ j, Module.Projective R (chainQuot N j)) :
    Module.Projective R (⨆ j, N j : Submodule R M) := by
  refine projective_of_wellOrderedChain N fun j ↦ ?_
  have := hQ j
  have hle := below_le hmono j
  set q := ((below N j).comap (N j).subtype).mkQ with hq
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  have hqs : ∀ y, q (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  have hsinj : Function.Injective s := Function.LeftInverse.injective hqs
  set f := (N j).subtype ∘ₗ s with hf
  have hfinj : Function.Injective f := (N j).injective_subtype.comp hsinj
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · exact projective_of_linearEquiv (R := R) (LinearEquiv.ofInjective f hfinj)
  · refine Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
    obtain ⟨y, rfl⟩ := hx'
    have h0 : q (s y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [hqs] at h0
    simp [h0]
  · refine le_antisymm (sup_le hle ?_) fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      exact (s y).property
    · set u : (N j : Type u) := ⟨x, hx⟩
      have h1 : ((u - s (q u) : (N j : Type u)) : M) ∈ below N j := by
        have h0 : u - s (q u) ∈ LinearMap.ker q :=
          LinearMap.mem_ker.mpr (by rw [map_sub, hqs, sub_self])
        rw [hq, Submodule.ker_mkQ] at h0
        exact h0
      have h2 : ((s (q u) : (N j : Type u)) : M) ∈ LinearMap.range f := ⟨q u, rfl⟩
      have : x = ((u - s (q u) : (N j : Type u)) : M) + ((s (q u) : (N j : Type u)) : M) := by
        push_cast; abel
      rw [this]
      exact Submodule.add_mem_sup h1 h2

/-- `Finsupp`'s additive group, stated for `α →₀ R` directly: otherwise matching
`Finsupp.instAddCommGroup` against `AddCommGroup (α →₀ R)` needs a nested synthesis of
`AddCommGroup R` that the default `maxSynthPendingDepth` does not allow. -/
noncomputable local instance {α : Type*} : AddCommGroup (α →₀ R) := Finsupp.instAddCommGroup

section Step

variable {M : Type u} [AddCommGroup M] [Module R M] (N : ι → Submodule R M)

/-- The disjoint union of the stages. -/
abbrev Gen : Type u := Σ j : ι, (N j : Type u)

/-- The `j`-th stage as a fibre of `Gen N`. -/
abbrev sm (j : ι) : ↥(N j) → Gen N := fun x ↦ ⟨j, x⟩

omit [LinearOrder ι] in
theorem sm_injective (j : ι) : Function.Injective (sm N j) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2

/-- The free module on the disjoint union of the stages. -/
abbrev FreeP : Type u := Gen N →₀ R

/-- `(Σ j, N j) →₀ R → M`. -/
noncomputable def phi : FreeP N →ₗ[R] M :=
  Finsupp.linearCombination R fun σ : Gen N ↦ (σ.2 : M)

/-- Elements supported over stages `≤ j`. -/
noncomputable def suppLE (j : ι) : Submodule R (FreeP N) :=
  Finsupp.supported R R {σ : Gen N | σ.1 ≤ j}

/-- Elements supported over stages `< j`. -/
noncomputable def suppLT (j : ι) : Submodule R (FreeP N) :=
  Finsupp.supported R R {σ : Gen N | σ.1 < j}

/-- The kernel stages. -/
noncomputable def zst (j : ι) : Submodule R (FreeP N) := LinearMap.ker (phi N) ⊓ suppLE N j

/-- Inclusion of the `j`-th fibre. -/
noncomputable def eps (j : ι) : ((N j : Type u) →₀ R) →ₗ[R] FreeP N :=
  Finsupp.lmapDomain R R (sm N j)

/-- Restriction to the `j`-th fibre. -/
noncomputable def theta (j : ι) : FreeP N →ₗ[R] ((N j : Type u) →₀ R) :=
  Finsupp.lcomapDomain (sm N j) (sm_injective N j)

/-- `x ↦ ∑ xₙ n` on the `j`-th fibre, with values in `N j`. -/
noncomputable def lc (j : ι) : ((N j : Type u) →₀ R) →ₗ[R] (N j : Type u) :=
  Finsupp.linearCombination R fun x : (N j : Type u) ↦ x

/-- The syzygy map `(N j →₀ R) → chainQuot N j`. -/
noncomputable def psi (j : ι) : ((N j : Type u) →₀ R) →ₗ[R] chainQuot N j :=
  ((below N j).comap (N j).subtype).mkQ ∘ₗ lc N j

theorem mem_suppLE {j : ι} {z : FreeP N} :
    z ∈ suppLE N j ↔ ∀ σ : Gen N, ¬ σ.1 ≤ j → z σ = 0 :=
  Finsupp.mem_supported' R z

theorem mem_suppLT {j : ι} {z : FreeP N} :
    z ∈ suppLT N j ↔ ∀ σ : Gen N, ¬ σ.1 < j → z σ = 0 :=
  Finsupp.mem_supported' R z

theorem mem_zst {j : ι} {z : FreeP N} : z ∈ zst N j ↔ phi N z = 0 ∧ z ∈ suppLE N j :=
  Iff.rfl

theorem suppLT_le_suppLE (j : ι) : suppLT N j ≤ suppLE N j := fun _ hz ↦
  (mem_suppLE N).mpr fun σ hσ ↦ (mem_suppLT N).mp hz σ fun h ↦ hσ h.le

theorem psi_eq_zero_iff {j : ι} {w : ((N j : Type u) →₀ R)} :
    psi N j w = 0 ↔ ((lc N j w : (N j : Type u)) : M) ∈ below N j := by
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

omit [LinearOrder ι] in
theorem theta_apply (j : ι) (z : FreeP N) (x : (N j : Type u)) :
    theta N j z x = z ⟨j, x⟩ := rfl

omit [LinearOrder ι] in
theorem eps_apply (j : ι) (w : ((N j : Type u) →₀ R)) (x : (N j : Type u)) :
    eps N j w ⟨j, x⟩ = w x :=
  Finsupp.mapDomain_apply_of_injective (sm_injective N j) w x

omit [LinearOrder ι] in
theorem eps_apply_of_ne {j i : ι} (h : i ≠ j) (w : ((N j : Type u) →₀ R))
    (x : (N i : Type u)) : eps N j w ⟨i, x⟩ = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨y, hy⟩
  exact h (congrArg Sigma.fst hy).symm

omit [LinearOrder ι] in
theorem theta_eps (j : ι) (w : ((N j : Type u) →₀ R)) : theta N j (eps N j w) = w := by
  refine Finsupp.ext fun x ↦ ?_
  rw [theta_apply, eps_apply]

theorem theta_eq_zero_of_mem_suppLT {j : ι} {p : FreeP N} (hp : p ∈ suppLT N j) :
    theta N j p = 0 := by
  refine Finsupp.ext fun x ↦ ?_
  rw [theta_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact (mem_suppLT N).mp hp _ (lt_irrefl j)

theorem eps_mem_suppLE (j : ι) (w : ((N j : Type u) →₀ R)) : eps N j w ∈ suppLE N j := by
  refine (mem_suppLE N).mpr fun σ hσ ↦ ?_
  obtain ⟨i, x⟩ := σ
  exact eps_apply_of_ne N (fun h ↦ hσ (le_of_eq h)) w x

theorem sub_eps_theta_mem_suppLT {j : ι} {z : FreeP N} (hz : z ∈ suppLE N j) :
    z - eps N j (theta N j z) ∈ suppLT N j := by
  refine (mem_suppLT N).mpr fun σ hσ ↦ ?_
  obtain ⟨i, x⟩ := σ
  change ¬ i < j at hσ
  rcases eq_or_ne i j with rfl | hij
  · rw [Finsupp.sub_apply, eps_apply, theta_apply, sub_self]
  · have h1 : z ⟨i, x⟩ = 0 :=
      (mem_suppLE N).mp hz _ fun h ↦ hσ (lt_of_le_of_ne h hij)
    rw [Finsupp.sub_apply, h1, eps_apply_of_ne N hij, sub_zero]

omit [LinearOrder ι] in
theorem phi_eps (j : ι) (w : ((N j : Type u) →₀ R)) :
    phi N (eps N j w) = ((lc N j w : (N j : Type u)) : M) := by
  rw [phi, eps, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain, lc,
    ← Submodule.subtype_apply, Finsupp.apply_linearCombination]
  rfl

theorem map_phi_suppLT (j : ι) : Submodule.map (phi N) (suppLT N j) = below N j := by
  rw [phi, suppLT, ← Finsupp.span_image_eq_map_linearCombination]
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le fun i hi x hx ↦ ?_)
  · rintro _ ⟨σ, hσ, rfl⟩
    exact (le_iSup₂_of_le σ.1 hσ le_rfl : N σ.1 ≤ below N j) σ.2.property
  · exact Submodule.subset_span ⟨⟨i, ⟨x, hx⟩⟩, hi, rfl⟩

omit [LinearOrder ι] in
theorem range_phi : LinearMap.range (phi N) = ⨆ j, N j := by
  rw [phi, Finsupp.range_linearCombination]
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i x hx ↦ ?_)
  · rintro _ ⟨σ, rfl⟩
    exact (le_iSup N σ.1) σ.2.property
  · exact Submodule.subset_span ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩

/-- A nonzero element of `FreeP N` is supported over `≤ k` for some `k` with `z ⟨k, _⟩ ≠ 0`. -/
theorem exists_mem_suppLE {z : FreeP N} (hz : z ≠ 0) :
    ∃ σ : Gen N, z σ ≠ 0 ∧ z ∈ suppLE N σ.1 := by
  classical
  have hne : (z.support.image Sigma.fst).Nonempty :=
    (Finsupp.support_nonempty_iff.mpr hz).image _
  obtain ⟨σ, hσ, hσk⟩ := Finset.mem_image.mp ((z.support.image Sigma.fst).max'_mem hne)
  refine ⟨σ, Finsupp.mem_support_iff.mp hσ, (mem_suppLE N).mpr fun τ hτ ↦ ?_⟩
  by_contra hne'
  apply hτ
  rw [hσk]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hne'))

theorem zst_mono : Monotone (zst N) := by
  intro a b hab z hz
  refine (mem_zst N).mpr ⟨((mem_zst N).mp hz).1, (mem_suppLE N).mpr fun σ hσ ↦ ?_⟩
  exact (mem_suppLE N).mp ((mem_zst N).mp hz).2 σ fun h ↦ hσ (h.trans hab)

theorem iSup_zst : (⨆ j, zst N j) = LinearMap.ker (phi N) := by
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun z hz ↦ ?_
  rcases eq_or_ne z 0 with rfl | hne
  · exact zero_mem _
  obtain ⟨σ, -, hσ⟩ := exists_mem_suppLE N hne
  exact le_iSup (zst N) σ.1 ((mem_zst N).mpr ⟨hz, hσ⟩)

theorem below_zst (j : ι) : below (zst N) j = LinearMap.ker (phi N) ⊓ suppLT N j := by
  refine le_antisymm (iSup₂_le fun i hi z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨h1, h2⟩ := (mem_zst N).mp hz
    exact ⟨h1, (mem_suppLT N).mpr fun σ hσ ↦
      (mem_suppLE N).mp h2 σ fun h ↦ hσ (lt_of_le_of_lt h hi)⟩
  rcases eq_or_ne z 0 with rfl | hne
  · exact zero_mem _
  obtain ⟨σ, hσs, hσ⟩ := exists_mem_suppLE N hne
  have hσj : σ.1 < j := by
    by_contra h
    exact hσs ((mem_suppLT N).mp hz.2 σ h)
  exact (le_iSup₂_of_le σ.1 hσj le_rfl : zst N σ.1 ≤ below (zst N) j)
    ((mem_zst N).mpr ⟨hz.1, hσ⟩)

/-- The `j`-th fibre restriction maps the `j`-th kernel stage into `ker (psi N j)`. -/
theorem psi_theta_eq_zero {j : ι} {z : FreeP N} (hz : z ∈ zst N j) :
    psi N j (theta N j z) = 0 := by
  rw [psi_eq_zero_iff, ← phi_eps, ← map_phi_suppLT N j]
  obtain ⟨hz1, hz2⟩ := (mem_zst N).mp hz
  have h := sub_eps_theta_mem_suppLT N hz2
  refine ⟨-(z - eps N j (theta N j z)), neg_mem h, ?_⟩
  rw [map_neg, map_sub, hz1]
  abel

/-- The comparison map `zst N j → ker (psi N j)`. -/
noncomputable def cmp (j : ι) : (zst N j : Type u) →ₗ[R] (LinearMap.ker (psi N j) : Type u) :=
  LinearMap.codRestrict _ (theta N j ∘ₗ (zst N j).subtype) fun z ↦ psi_theta_eq_zero N z.property

theorem cmp_apply (j : ι) (z : (zst N j : Type u)) :
    ((cmp N j z : (LinearMap.ker (psi N j) : Type u)) : ((N j : Type u) →₀ R)) =
      theta N j z :=
  rfl

theorem cmp_surjective (j : ι) : Function.Surjective (cmp N j) := by
  rintro ⟨w, hw⟩
  have hw' := (psi_eq_zero_iff N).mp (LinearMap.mem_ker.mp hw)
  rw [← map_phi_suppLT N j] at hw'
  obtain ⟨p, hp, hpw⟩ := hw'
  have hmem : eps N j w - p ∈ zst N j := by
    refine (mem_zst N).mpr ⟨?_, sub_mem (eps_mem_suppLE N j w) (suppLT_le_suppLE N j hp)⟩
    rw [map_sub, phi_eps, hpw, sub_self]
  refine ⟨⟨eps N j w - p, hmem⟩, Subtype.ext ?_⟩
  rw [cmp_apply]
  change theta N j (eps N j w - p) = w
  rw [map_sub, theta_eps, theta_eq_zero_of_mem_suppLT N hp, sub_zero]

theorem ker_cmp (j : ι) :
    LinearMap.ker (cmp N j) = (below (zst N) j).comap (zst N j).subtype := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_comap, below_zst]
  obtain ⟨hz1, hz2⟩ := (mem_zst N).mp z.property
  constructor
  · intro h
    have h' : theta N j z = 0 := by rw [← cmp_apply, h]; rfl
    refine ⟨hz1, ?_⟩
    have := sub_eps_theta_mem_suppLT N hz2
    rwa [h', map_zero, sub_zero] at this
  · intro h
    exact Subtype.ext ((cmp_apply N j z).trans (theta_eq_zero_of_mem_suppLT N h.2))

/-- The consecutive quotient of the kernel chain is the syzygy `ker (psi N j)`. -/
noncomputable def chainQuotZstEquiv (j : ι) :
    chainQuot (zst N) j ≃ₗ[R] (LinearMap.ker (psi N j) : Type u) :=
  (Submodule.quotEquivOfEq _ _ (ker_cmp N j).symm).trans
    (LinearMap.quotKerEquivOfSurjective (cmp N j) (cmp_surjective N j))

theorem psi_surjective (j : ι) : Function.Surjective (psi N j) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  refine ⟨Finsupp.single x 1, ?_⟩
  rw [psi, LinearMap.comp_apply, lc, Finsupp.linearCombination_single, one_smul]

/-- **Inductive step of Proposition 0.1.** -/
theorem hasProjectiveDimensionLT_iSup_of_chain_step [WellFoundedLT ι] (n : ℕ)
    (ih : ∀ (M' : Type u) [AddCommGroup M'] [Module R M'] (N' : ι → Submodule R M'),
      Monotone N' → (∀ j, HasProjectiveDimensionLT (ModuleCat.of R (chainQuot N' j)) (n + 1)) →
        HasProjectiveDimensionLT (ModuleCat.of R (⨆ j, N' j : Submodule R M')) (n + 1))
    (hQ : ∀ j, HasProjectiveDimensionLT (ModuleCat.of R (chainQuot N j)) (n + 2)) :
    HasProjectiveDimensionLT (ModuleCat.of R (⨆ j, N j : Submodule R M)) (n + 2) := by
  -- the syzygies of the quotients
  have hW : ∀ j, HasProjectiveDimensionLT (ModuleCat.of R (chainQuot (zst N) j)) (n + 1) := by
    intro j
    have h := pd_X₁ (LinearMap.ker (psi N j)).subtype (psi N j) (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_ker_map (psi N j)) (psi_surjective N j) (n + 1)
      (pd_of_projective _ n) (hQ j)
    exact hasProjectiveDimensionLT_of_iso (chainQuotZstEquiv N j).symm.toModuleIso (n + 1)
  have hZ := ih (FreeP N) (zst N) (zst_mono N) hW
  rw [iSup_zst] at hZ
  -- the free cover of the union
  set Φ' : FreeP N →ₗ[R] (⨆ j, N j : Submodule R M) :=
    (phi N).codRestrict _ fun z ↦ (range_phi N) ▸ LinearMap.mem_range_self _ z
  have hker : LinearMap.ker Φ' = LinearMap.ker (phi N) := by
    ext z
    simp only [LinearMap.mem_ker, Φ']
    rw [← Subtype.coe_inj]
    rfl
  have hsurj : Function.Surjective Φ' := by
    rintro ⟨y, hy⟩
    rw [← range_phi N] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩
  have hZ' : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker Φ')) (n + 1) := by
    rw [hker]; exact hZ
  exact pd_X₃ (LinearMap.ker Φ').subtype Φ' (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) hsurj (n + 1) hZ' (pd_of_projective _ (n + 1))

end Step

/-- **Auslander's filtration lemma** (Osofsky 1968, Proposition 0.1): if every consecutive
quotient `N j / ⨆ i < j, N i` of a well-ordered chain of submodules has `pd < n + 1`, then
`⨆ j, N j` has `pd < n + 1`. -/
theorem hasProjectiveDimensionLT_iSup_of_chain [WellFoundedLT ι] (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module R M] (N : ι → Submodule R M), Monotone N →
      (∀ j, HasProjectiveDimensionLT (ModuleCat.of R (chainQuot N j)) (n + 1)) →
        HasProjectiveDimensionLT (ModuleCat.of R (⨆ j, N j : Submodule R M)) (n + 1) := by
  induction n with
  | zero =>
    intro M _ _ N hmono hQ
    have := projective_iSup_of_chain N hmono fun j ↦ projective_of_pd_one (hQ j)
    exact pd_of_projective _ 0
  | succ n ih =>
    intro M _ _ N _ hQ
    exact hasProjectiveDimensionLT_iSup_of_chain_step N n (fun M' _ _ N' h1 h2 ↦ ih N' h1 h2) hQ

/-- **Osofsky 1968, Corollary 0.3**: if every stage `N j` and every partial union
`⨆ i < j, N i` of a well-ordered chain has `pd < n + 1`, then `⨆ j, N j` has `pd < n + 2`. -/
theorem hasProjectiveDimensionLT_iSup_of_chain_succ [WellFoundedLT ι] {M : Type u} [AddCommGroup M] [Module R M]
    (n : ℕ) (N : ι → Submodule R M) (hmono : Monotone N)
    (hN : ∀ j, HasProjectiveDimensionLT (ModuleCat.of R (N j)) (n + 1))
    (hB : ∀ j, HasProjectiveDimensionLT (ModuleCat.of R (below N j)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R (⨆ j, N j : Submodule R M)) (n + 2) := by
  refine hasProjectiveDimensionLT_iSup_of_chain (n + 1) N hmono fun j ↦ ?_
  have hle := below_le hmono j
  have hex : Function.Exact (Submodule.inclusion hle)
      ((below N j).comap (N j).subtype).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]
  exact pd_X₃ (Submodule.inclusion hle) _ (Submodule.inclusion_injective hle) hex
    (Submodule.mkQ_surjective _) (n + 1) (hB j)
    (hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega))

end Chain

/-! ## Finitary closures and the cardinal induction -/

section Closure

variable {M : Type u}

/-- `s` is closed under the finitary operation `c`. -/
def IsCClosed (c : Finset M → Set M) (s : Set M) : Prop :=
  ∀ t : Finset M, (t : Set M) ⊆ s → c t ⊆ s

/-- One closure step. -/
def cStep (c : Finset M → Set M) (s : Set M) : Set M :=
  s ∪ ⋃ (t : Finset M) (_ : (t : Set M) ⊆ s), c t

/-- Iterated closure steps. -/
def cIter (c : Finset M → Set M) (s : Set M) : ℕ → Set M
  | 0 => s
  | n + 1 => cStep c (cIter c s n)

/-- The `c`-closure of `s`. -/
def cClosure (c : Finset M → Set M) (s : Set M) : Set M := ⋃ n, cIter c s n

variable (c : Finset M → Set M)

theorem subset_cClosure (s : Set M) : s ⊆ cClosure c s :=
  Set.subset_iUnion (cIter c s) 0

theorem cIter_mono_right (s : Set M) : Monotone (cIter c s) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

theorem cStep_mono {s s' : Set M} (h : s ⊆ s') : cStep c s ⊆ cStep c s' :=
  Set.union_subset_union h (Set.iUnion₂_subset fun t ht ↦
    Set.subset_iUnion₂_of_subset t (ht.trans h) le_rfl)

theorem cIter_mono_left {s s' : Set M} (h : s ⊆ s') (n : ℕ) : cIter c s n ⊆ cIter c s' n := by
  induction n with
  | zero => exact h
  | succ n ih => exact cStep_mono c ih

theorem cClosure_mono {s s' : Set M} (h : s ⊆ s') : cClosure c s ⊆ cClosure c s' :=
  Set.iUnion_mono fun n ↦ cIter_mono_left c h n

/-- A finite subset of the union of a monotone sequence of sets lies in one of them. -/
theorem exists_finset_subset_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {f : ι → Set M} (hf : Monotone f) (t : Finset M)
    (ht : (t : Set M) ⊆ ⋃ i, f i) : ∃ i, (t : Set M) ⊆ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a t _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at ht
    obtain ⟨i, hi⟩ := ih ht.2
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht.1
    obtain ⟨l, hil, hkl⟩ := directed_of (· ≤ ·) i k
    exact ⟨l, by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hf hkl hk, hi.trans (hf hil)⟩⟩

theorem isCClosed_cClosure (s : Set M) : IsCClosed c (cClosure c s) := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_finset_subset_of_monotone (cIter_mono_right c s) t ht
  refine subset_trans ?_ (Set.subset_iUnion _ (n + 1))
  intro x hx
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, hn, hx⟩)

theorem cClosure_subset {s G : Set M} (hsG : s ⊆ G) (hG : IsCClosed c G) : cClosure c s ⊆ G := by
  refine Set.iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact hsG
  | succ n ih => exact Set.union_subset ih (Set.iUnion₂_subset fun t ht ↦ hG t (ht.trans ih))

/-- A nonempty directed union of `c`-closed sets is `c`-closed. -/
theorem isCClosed_iUnion {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → Set M} (hf : Monotone f) (hc : ∀ i, IsCClosed c (f i)) :
    IsCClosed c (⋃ i, f i) := by
  intro t ht
  obtain ⟨i, hi⟩ := exists_finset_subset_of_monotone hf t ht
  exact (hc i t hi).trans (Set.subset_iUnion f i)

theorem mk_finset_le {α : Type u} {κ : Cardinal.{u}} (h : #α ≤ κ) (hκ : ℵ₀ ≤ κ) :
    #(Finset α) ≤ κ := by
  rcases finite_or_infinite α with hα | hα
  · exact (lt_aleph0_of_finite (Finset α)).le.trans hκ
  · rwa [mk_finset_of_infinite]

theorem mk_cStep_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hc : ∀ t, (c t).Countable) {s : Set M}
    (hs : #s ≤ κ) : #(cStep c s) ≤ κ := by
  classical
  have hU : (⋃ (t : Finset M) (_ : (t : Set M) ⊆ s), c t) =
      ⋃ t : Finset s, c (t.map (Function.Embedding.subtype _)) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hx⟩
      refine ⟨t.subtype (· ∈ s), ?_⟩
      convert hx
      ext y
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ Finset.mem_subtype.mp hz,
        fun hy ↦ ⟨⟨y, ht hy⟩, Finset.mem_subtype.mpr hy, rfl⟩⟩
    · rintro ⟨t, hx⟩
      refine ⟨_, ?_, hx⟩
      intro y hy
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact z.property
  rw [cStep, hU]
  refine (mk_union_le _ _).trans (add_le_of_le hκ hs ((mk_iUnion_le _).trans ?_))
  refine mul_le_of_le hκ (mk_finset_le hs hκ) (ciSup_le' fun t ↦ ?_)
  exact (le_aleph0_iff_set_countable.mpr (hc _)).trans hκ

theorem mk_cClosure_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hc : ∀ t, (c t).Countable)
    {s : Set M} (hs : #s ≤ κ) : #(cClosure c s) ≤ κ := by
  have hn : ∀ n, #(cIter c s n) ≤ κ := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact mk_cStep_le c hκ hc ih
  have hU : cClosure c s = ⋃ n : ULift.{u} ℕ, cIter c s n.down := by
    ext x; simp [cClosure]
  rw [hU]
  refine (mk_iUnion_le _).trans (mul_le_of_le hκ ?_ (ciSup_le' fun n ↦ hn n.down))
  simpa using hκ

end Closure

section Cardinal

variable {M : Type u} [AddCommGroup M] [Module R M]

theorem projective_span_empty : Module.Projective R (Submodule.span R (∅ : Set M)) := by
  rw [Submodule.span_empty]
  exact projective_bot

/-- **The cardinal induction** (Osofsky 1968, proof of Theorem 1.3; Auslander's Corollary 3 at
`k = 0`).  Let `c` be a finitary operation with countable values and `S` a set such that the span
of every countable `c`-closed subset of `S` is projective.  Then the span of every `c`-closed
subset of `S` of cardinality `≤ ℵ_ n` has projective dimension `≤ n`. -/
theorem hasProjectiveDimensionLT_span_of_closed (c : Finset M → Set M)
    (hc : ∀ t, (c t).Countable) (S : Set M)
    (h0 : ∀ s ⊆ S, s.Countable → IsCClosed c s → Module.Projective R (Submodule.span R s))
    (n : ℕ) : ∀ s ⊆ S, IsCClosed c s → #s ≤ ℵ_ (n : Ordinal.{u}) →
      HasProjectiveDimensionLT (ModuleCat.of R (Submodule.span R s)) (n + 1) := by
  induction n with
  | zero =>
    intro s hsS hs hcard
    have := h0 s hsS (le_aleph0_iff_set_countable.mp (by simpa using hcard)) hs
    exact pd_of_projective _ 0
  | succ n ih =>
    intro s hsS hs hcard
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have := projective_span_empty (R := R) (M := M)
      exact pd_of_projective _ _
    have hne' : Nonempty s := hne.to_subtype
    set I := (ℵ_ ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType
    obtain ⟨f⟩ : Nonempty (s ↪ I) := by
      rw [← le_def, mk_ord_toType]; exact hcard
    set g : I → s := Function.invFun f
    have hg : Function.Surjective g := Function.invFun_surjective f.injective
    set gen : I → M := fun i ↦ (g i : M)
    have hgen : ∀ i, gen i ∈ s := fun i ↦ (g i).property
    have hκ : ℵ₀ ≤ ℵ_ (n : Ordinal.{u}) := aleph0_le_aleph _
    let A : I → Set M := fun γ ↦ cClosure c (gen '' Set.Iic γ)
    have hAs : ∀ γ, A γ ⊆ s := fun γ ↦ cClosure_subset c (by
      rintro _ ⟨i, -, rfl⟩; exact hgen i) hs
    have hAmono : Monotone A := fun a b hab ↦
      cClosure_mono c (Set.image_mono (Set.Iic_subset_Iic.mpr hab))
    have hAcard : ∀ γ, #(A γ) ≤ ℵ_ (n : Ordinal.{u}) := fun γ ↦
      mk_cClosure_le c hκ hc (mk_image_le.trans (mk_Iic_le_aleph n γ))
    let N : I → Submodule R M := fun γ ↦ Submodule.span R (A γ)
    have hNmono : Monotone N := fun a b hab ↦ Submodule.span_mono (hAmono hab)
    have hN : ∀ γ, HasProjectiveDimensionLT (ModuleCat.of R (N γ)) (n + 1) := fun γ ↦
      ih (A γ) ((hAs γ).trans hsS) (isCClosed_cClosure c _) (hAcard γ)
    have hB : ∀ γ, HasProjectiveDimensionLT (ModuleCat.of R (below N γ)) (n + 1) := by
      intro γ
      rcases isEmpty_or_nonempty (Set.Iio γ) with he | hne
      · have hbot : below N γ = ⊥ :=
          le_antisymm (iSup₂_le fun i hi ↦ (he.false ⟨i, hi⟩).elim) bot_le
        rw [hbot]
        have := projective_bot (R := R) (M := M)
        exact pd_of_projective _ _
      · let U : Set M := ⋃ β : Set.Iio γ, A β
        have hU : below N γ = Submodule.span R U := by
          rw [Submodule.span_iUnion]
          exact le_antisymm (iSup₂_le fun i hi ↦ le_iSup (fun β : Set.Iio γ ↦ N β) ⟨i, hi⟩)
            (iSup_le fun β ↦ le_iSup₂_of_le (f := fun i (_ : i < γ) ↦ N i) β.val β.property le_rfl)
        rw [hU]
        refine ih U ?_ ?_ ?_
        · exact (Set.iUnion_subset fun β : Set.Iio γ ↦ hAs β.val).trans hsS
        · exact isCClosed_iUnion c (fun a b hab ↦ hAmono hab) fun β ↦ isCClosed_cClosure c _
        · refine (mk_iUnion_le _).trans (mul_le_of_le hκ ?_ (ciSup_le' fun β ↦ hAcard β))
          have : #(Set.Iio γ) ≤ ℵ_ (n : Ordinal.{u}) := mk_Iio_le_aleph n γ
          simpa using this
    have hsup : (⨆ γ, N γ) = Submodule.span R s := by
      refine le_antisymm (iSup_le fun γ ↦ Submodule.span_mono (hAs γ)) ?_
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨i, hi⟩ := hg ⟨x, hx⟩
      have hxA : x ∈ A i := subset_cClosure c _ ⟨i, Set.mem_Iic.mpr le_rfl, by simp [gen, hi]⟩
      exact (le_iSup N i) (Submodule.subset_span hxA)
    have h := hasProjectiveDimensionLT_iSup_of_chain_succ n N hNmono hN hB
    rw [hsup] at h
    exact h

/-- **Auslander's Corollary 3 at `k = 0`**: if the span of every countable subset of `S` is
projective, the span of every subset of `S` of cardinality `≤ ℵ_ n` has `pd ≤ n`. -/
theorem hasProjectiveDimensionLT_span_of_mk_le_aleph (S : Set M)
    (h0 : ∀ s ⊆ S, s.Countable → Module.Projective R (Submodule.span R s)) (n : ℕ) {s : Set M}
    (hsS : s ⊆ S) (hs : #s ≤ ℵ_ (n : Ordinal.{u})) :
    HasProjectiveDimensionLT (ModuleCat.of R (Submodule.span R s)) (n + 1) :=
  hasProjectiveDimensionLT_span_of_closed (fun _ ↦ ∅) (fun _ ↦ Set.countable_empty) S
    (fun s hs hc _ ↦ h0 s hs hc) n s hsS (fun _ _ ↦ Set.empty_subset _) hs

end Cardinal

end AuslanderChain

/-- **Auslander's filtration proposition for `pd ≤ 1`** (`AuslanderChain`'s Corollary 0.3 at
`n = 0`).  A module that is the union of a well-ordered chain of projective submodules whose
partial unions are projective has projective dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_of_wellOrderedChain {ι : Type u} [LinearOrder ι]
    [WellFoundedLT ι] (N : ι → Submodule R M) (hmono : Monotone N) (htop : (⨆ j, N j) = ⊤)
    (hNproj : ∀ j : ι, Module.Projective R (N j))
    (hLproj : ∀ j : ι, Module.Projective R (⨆ i < j, N i : Submodule R M)) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have := AuslanderChain.hasProjectiveDimensionLT_iSup_of_chain_succ 0 N hmono
    (fun j ↦ have := hNproj j; ProjChangeOfRings.pd_of_projective _ 0)
    (fun j ↦ have := hLproj j; ProjChangeOfRings.pd_of_projective _ 0)
  exact hasProjectiveDimensionLT_of_iso
    ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).toModuleIso 2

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
