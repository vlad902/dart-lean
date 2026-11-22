module

public import DartLean.Slop.Valuation.Kaplansky

@[expose] public section

universe u

namespace DartLean

open Kaplansky

/-!
# FGC is stable under finite products

**Shores–Wiegand**, *Rings whose finitely generated modules are direct sums of cyclics*,
J. Algebra **32** (1974), 152–172, §1 (the remark that the FGC condition "is clearly preserved by
finite direct products"); Brandal, *Commutative rings whose finitely generated modules decompose*,
Springer LNM **723** (1979), Ch. I.  It is the closure property that makes the
Vámos–Brandal–Wiegand structure theorem ("`R` is FGC iff `R` is a finite product of maximal
valuation rings, almost maximal Bézout domains and torch rings") an *iff*; the repo already had
the "product" step for the auxiliary property `HasFaithfulSummand`
(`HasFaithfulSummand.prod`, `DartLean/Slop/Modules/VamosFGC.lean`) but not for `IsFGCRing` itself.

## The argument

Let `M` be a finitely generated `A × B`-module and `e = (1,0)`, `f = (0,1)` the two coordinate
idempotents.  Then `M = eM ⊕ fM` (`isCompl_prodFstSub_prodSndSub`), and `e` acts as the identity
on `eM`.  An `A × B`-module on which `e` acts as the identity *is* an `A`-module — the action
`a • x := (a, 0) • x` (`moduleOfFst`) — and, crucially, the two module structures have the **same
submodule lattice** (`fstSubmoduleOrderIso`) and the **same spans**
(`fstSubmoduleOrderIso_span`), because `(a, b) • x = (a, 0) • x` there.  So `eM` is finitely
generated over `A`, `IsFGCRing A` decomposes it into cyclic `A`-submodules, and those are
literally cyclic `A × B`-submodules.  Same for `fM` over `B`, and the two decompositions are
assembled by `IsSumOfCyclics.of_isCompl'`.

No commutativity of the index sets, no finiteness of the decompositions and no structure theory
is used; the proof works verbatim for `A × B` noncommutative, but `IsFGCRing` is stated for
`CommRing`.
-/

/-! ## Assembling two direct-sum decompositions across a complemented pair -/

section Assembly

variable {S : Type u} [CommRing S] {M : Type u} [AddCommGroup M] [Module S M]

/-- The disjointness computation behind `iSupIndep_sum`, for one block. -/
private theorem disjoint_block {ι : Type*} {C K : Submodule S M} (hd : Disjoint C K)
    {f : ι → Submodule S M} (hfC : ∀ i, f i ≤ C) (hf : iSupIndep f) (i : ι) :
    Disjoint (f i) ((⨆ (i' : ι) (_ : i' ≠ i), f i') ⊔ K) := by
  rw [Submodule.disjoint_def]
  intro x hx hx2
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.mp hx2
  have hyC : y ∈ C := (iSup_le fun i' => iSup_le fun _ => hfC i') hy
  have hk0 : k = 0 := by
    have hxC : x ∈ C := hfC i hx
    have hkC : k ∈ C := by
      have hk' : k = x - y := by rw [← hyk]; abel
      rw [hk']; exact sub_mem hxC hyC
    exact (Submodule.disjoint_def.mp hd) k hkC hk
  have hxy : x = y := by rw [← hyk, hk0, add_zero]
  rw [hxy] at hx ⊢
  exact (Submodule.disjoint_def.mp ((iSupIndep_def.mp hf) i)) y hx hy

/-- Independence of a `Sum`-indexed family whose two blocks live in disjoint submodules and are
independent within their block. -/
theorem iSupIndep_sum {ι κ : Type*} {C K : Submodule S M} (hd : Disjoint C K)
    {f : ι → Submodule S M} {g : κ → Submodule S M}
    (hfC : ∀ i, f i ≤ C) (hgK : ∀ j, g j ≤ K) (hf : iSupIndep f) (hg : iSupIndep g) :
    iSupIndep (Sum.elim f g) := by
  rw [iSupIndep_def]
  rintro (i | j)
  · refine Disjoint.mono_right ?_ (disjoint_block hd hfC hf i)
    refine iSup_le ?_
    rintro (i' | j')
    · refine iSup_le fun h => le_sup_of_le_left ?_
      refine le_iSup_of_le i' (le_iSup_of_le (fun he => h (congrArg Sum.inl he)) ?_)
      exact le_rfl
    · exact iSup_le fun _ => le_sup_of_le_right (hgK j')
  · refine Disjoint.mono_right ?_ (disjoint_block hd.symm hgK hg j)
    refine iSup_le ?_
    rintro (i' | j')
    · exact iSup_le fun _ => le_sup_of_le_right (hfC i')
    · refine iSup_le fun h => le_sup_of_le_left ?_
      refine le_iSup_of_le j' (le_iSup_of_le (fun he => h (congrArg Sum.inr he)) ?_)
      exact le_rfl

/-- **If `M = C ⊕ K` and both `C` and `K` are direct sums of cyclic submodules, so is `M`.**
The two-sided companion of `IsSumOfCyclics.of_isCompl` (which peels one cyclic summand). -/
theorem IsSumOfCyclics.of_isCompl' {C K : Submodule S M} (hCK : IsCompl C K)
    (hC : IsSumOfCyclics S C) (hK : IsSumOfCyclics S K) : IsSumOfCyclics S M := by
  obtain ⟨ι, N, hintN, hprinN⟩ := hC
  obtain ⟨κ, P, hintP, hprinP⟩ := hK
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableEq κ := Classical.decEq κ
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hintN hintP
  obtain ⟨hindN, htopN⟩ := hintN
  obtain ⟨hindP, htopP⟩ := hintP
  set f : ι → Submodule S M := fun i => (N i).map C.subtype with hf
  set g : κ → Submodule S M := fun j => (P j).map K.subtype with hg
  have hsupf : (⨆ i, f i) = C := by
    rw [hf, ← Submodule.map_iSup, htopN, Submodule.map_top, Submodule.range_subtype]
  have hsupg : (⨆ j, g j) = K := by
    rw [hg, ← Submodule.map_iSup, htopP, Submodule.map_top, Submodule.range_subtype]
  have hfC : ∀ i, f i ≤ C := fun i => hsupf ▸ le_iSup f i
  have hgK : ∀ j, g j ≤ K := fun j => hsupg ▸ le_iSup g j
  refine ⟨ι ⊕ κ, Sum.elim f g, ?_, ?_⟩
  · let _ : DecidableEq (ι ⊕ κ) := Classical.decEq _
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_sum hCK.disjoint hfC hgK
      (LinearMap.iSupIndep_map C.subtype Subtype.val_injective hindN)
      (LinearMap.iSupIndep_map K.subtype Subtype.val_injective hindP), ?_⟩
    rw [iSup_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hsupf, hsupg]
    exact hCK.sup_eq_top
  · rintro (i | j)
    · exact (hprinN i).map C.subtype
    · exact (hprinP j).map K.subtype

end Assembly

/-! ## An `A × B`-module on which `(1, 0)` acts as the identity is an `A`-module -/

section Coordinate

variable {A B : Type u} [CommRing A] [CommRing B]
variable {M : Type u} [AddCommGroup M] [Module (A × B) M]

/-- The `A`-module structure `a • x := (a, 0) • x` on an `A × B`-module on which the idempotent
`(1, 0)` acts as the identity. -/
@[instance_reducible] def moduleOfFst (hM : ∀ x : M, ((1, 0) : A × B) • x = x) : Module A M where
  smul a x := ((a, 0) : A × B) • x
  one_smul x := hM x
  mul_smul a a' x := by
    change ((a * a', 0) : A × B) • x = ((a, 0) : A × B) • (((a', 0) : A × B) • x)
    rw [smul_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  smul_zero _ := smul_zero _
  smul_add _ _ _ := smul_add _ _ _
  add_smul a a' x := by
    change ((a + a', 0) : A × B) • x = ((a, 0) : A × B) • x + ((a', 0) : A × B) • x
    rw [← add_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  zero_smul x := by
    change ((0, 0) : A × B) • x = 0
    rw [show ((0, 0) : A × B) = 0 by refine Prod.ext ?_ ?_ <;> simp, zero_smul]

/-- The `B`-module structure `b • x := (0, b) • x` on an `A × B`-module on which `(0, 1)` acts as
the identity. -/
@[instance_reducible] def moduleOfSnd (hM : ∀ x : M, ((0, 1) : A × B) • x = x) : Module B M where
  smul b x := ((0, b) : A × B) • x
  one_smul x := hM x
  mul_smul b b' x := by
    change ((0, b * b') : A × B) • x = ((0, b) : A × B) • (((0, b') : A × B) • x)
    rw [smul_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  smul_zero _ := smul_zero _
  smul_add _ _ _ := smul_add _ _ _
  add_smul b b' x := by
    change ((0, b + b') : A × B) • x = ((0, b) : A × B) • x + ((0, b') : A × B) • x
    rw [← add_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  zero_smul x := by
    change ((0, 0) : A × B) • x = 0
    rw [show ((0, 0) : A × B) = 0 by refine Prod.ext ?_ ?_ <;> simp, zero_smul]

theorem smul_eq_fst (hM : ∀ x : M, ((1, 0) : A × B) • x = x) (r : A × B) (x : M) :
    letI := moduleOfFst hM
    r • x = (r.1 : A) • x := by
  let := moduleOfFst hM
  change r • x = ((r.1, 0) : A × B) • x
  conv_lhs => rw [← hM x]
  rw [smul_smul]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

theorem smul_eq_snd (hM : ∀ x : M, ((0, 1) : A × B) • x = x) (r : A × B) (x : M) :
    letI := moduleOfSnd hM
    r • x = (r.2 : B) • x := by
  let := moduleOfSnd hM
  change r • x = ((0, r.2) : A × B) • x
  conv_lhs => rw [← hM x]
  rw [smul_smul]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- The `A`-submodules and the `A × B`-submodules of such an `M` are literally the same sets. -/
def fstSubmoduleOrderIso (hM : ∀ x : M, ((1, 0) : A × B) • x = x) :
    letI := moduleOfFst hM
    Submodule A M ≃o Submodule (A × B) M :=
  letI := moduleOfFst hM
  { toFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun r _ hm => by
          rw [smul_eq_fst hM r]; exact N.smul_mem r.1 hm }
    invFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun a _ hm => N.smul_mem ((a, 0) : A × B) hm }
    left_inv := fun N => by ext x; rfl
    right_inv := fun N => by ext x; rfl
    map_rel_iff' := Iff.rfl }

def sndSubmoduleOrderIso (hM : ∀ x : M, ((0, 1) : A × B) • x = x) :
    letI := moduleOfSnd hM
    Submodule B M ≃o Submodule (A × B) M :=
  letI := moduleOfSnd hM
  { toFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun r _ hm => by
          rw [smul_eq_snd hM r]; exact N.smul_mem r.2 hm }
    invFun := fun N =>
      { carrier := (N : Set M)
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun b _ hm => N.smul_mem ((0, b) : A × B) hm }
    left_inv := fun N => by ext x; rfl
    right_inv := fun N => by ext x; rfl
    map_rel_iff' := Iff.rfl }

theorem fstSubmoduleOrderIso_span (hM : ∀ x : M, ((1, 0) : A × B) • x = x) (T : Set M) :
    letI := moduleOfFst hM
    fstSubmoduleOrderIso hM (Submodule.span A T) = Submodule.span (A × B) T := by
  let := moduleOfFst hM
  refine le_antisymm ?_ (Submodule.span_le.mpr Submodule.subset_span)
  intro x hx
  have hx' : x ∈ Submodule.span A T := hx
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (A × B) T) ?_ ?_ ?_ ?_ hx'
  · intro y hy; exact Submodule.subset_span hy
  · exact (Submodule.span (A × B) T).zero_mem
  · intro y z _ _ hy hz; exact (Submodule.span (A × B) T).add_mem hy hz
  · intro a y _ hy
    have : a • y = ((a, 0) : A × B) • y := rfl
    rw [this]
    exact (Submodule.span (A × B) T).smul_mem _ hy

theorem sndSubmoduleOrderIso_span (hM : ∀ x : M, ((0, 1) : A × B) • x = x) (T : Set M) :
    letI := moduleOfSnd hM
    sndSubmoduleOrderIso hM (Submodule.span B T) = Submodule.span (A × B) T := by
  let := moduleOfSnd hM
  refine le_antisymm ?_ (Submodule.span_le.mpr Submodule.subset_span)
  intro x hx
  have hx' : x ∈ Submodule.span B T := hx
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (A × B) T) ?_ ?_ ?_ ?_ hx'
  · intro y hy; exact Submodule.subset_span hy
  · exact (Submodule.span (A × B) T).zero_mem
  · intro y z _ _ hy hz; exact (Submodule.span (A × B) T).add_mem hy hz
  · intro b y _ hy
    have : b • y = ((0, b) : A × B) • y := rfl
    rw [this]
    exact (Submodule.span (A × B) T).smul_mem _ hy

theorem finite_of_fst (hM : ∀ x : M, ((1, 0) : A × B) • x = x) (hfin : Module.Finite (A × B) M) :
    letI := moduleOfFst hM
    Module.Finite A M := by
  let := moduleOfFst hM
  rw [Module.finite_def] at hfin ⊢
  obtain ⟨T, hT⟩ := hfin
  refine ⟨T, (fstSubmoduleOrderIso hM).injective ?_⟩
  rw [fstSubmoduleOrderIso_span hM (↑T : Set M), hT, map_top]

theorem finite_of_snd (hM : ∀ x : M, ((0, 1) : A × B) • x = x) (hfin : Module.Finite (A × B) M) :
    letI := moduleOfSnd hM
    Module.Finite B M := by
  let := moduleOfSnd hM
  rw [Module.finite_def] at hfin ⊢
  obtain ⟨T, hT⟩ := hfin
  refine ⟨T, (sndSubmoduleOrderIso hM).injective ?_⟩
  rw [sndSubmoduleOrderIso_span hM (↑T : Set M), hT, map_top]

/-- If `A` is FGC then every finitely generated `A × B`-module on which `(1, 0)` acts as the
identity is a direct sum of cyclic submodules. -/
theorem isSumOfCyclics_of_fst (hA : IsFGCRing A) (hM : ∀ x : M, ((1, 0) : A × B) • x = x)
    (hfin : Module.Finite (A × B) M) : IsSumOfCyclics (A × B) M := by
  let := moduleOfFst hM
  obtain ⟨ι, N, hint, hprin⟩ := hA M (finite_of_fst hM hfin)
  refine ⟨ι, fun i => fstSubmoduleOrderIso hM (N i), ?_, ?_⟩
  · let _ := Classical.decEq ι
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨(iSupIndep_map_orderIso_iff (fstSubmoduleOrderIso hM)).mpr hint.1, ?_⟩
    rw [← (fstSubmoduleOrderIso hM).map_iSup, hint.2, map_top]
  · intro i
    obtain ⟨x, hx⟩ := (hprin i).principal
    refine ⟨x, ?_⟩
    change (fstSubmoduleOrderIso hM) (N i) = Submodule.span (A × B) {x}
    rw [hx, fstSubmoduleOrderIso_span hM ({x} : Set M)]

theorem isSumOfCyclics_of_snd (hB : IsFGCRing B) (hM : ∀ x : M, ((0, 1) : A × B) • x = x)
    (hfin : Module.Finite (A × B) M) : IsSumOfCyclics (A × B) M := by
  let := moduleOfSnd hM
  obtain ⟨ι, N, hint, hprin⟩ := hB M (finite_of_snd hM hfin)
  refine ⟨ι, fun i => sndSubmoduleOrderIso hM (N i), ?_, ?_⟩
  · let _ := Classical.decEq ι
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨(iSupIndep_map_orderIso_iff (sndSubmoduleOrderIso hM)).mpr hint.1, ?_⟩
    rw [← (sndSubmoduleOrderIso hM).map_iSup, hint.2, map_top]
  · intro i
    obtain ⟨x, hx⟩ := (hprin i).principal
    refine ⟨x, ?_⟩
    change (sndSubmoduleOrderIso hM) (N i) = Submodule.span (A × B) {x}
    rw [hx, sndSubmoduleOrderIso_span hM ({x} : Set M)]

end Coordinate

/-! ## The coordinate summands of an `A × B`-module -/

section Split

variable {A B : Type u} [CommRing A] [CommRing B]
variable (M : Type u) [AddCommGroup M] [Module (A × B) M]

/-- `e M` for `e = (1, 0)`. -/
def prodFstSub : Submodule (A × B) M :=
  LinearMap.range (LinearMap.lsmul (A × B) M ((1, 0) : A × B))

/-- `f M` for `f = (0, 1)`. -/
def prodSndSub : Submodule (A × B) M :=
  LinearMap.range (LinearMap.lsmul (A × B) M ((0, 1) : A × B))

variable {M}

theorem mem_prodFstSub {x : M} : x ∈ prodFstSub (A := A) (B := B) M ↔ ((1, 0) : A × B) • x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change ((1, 0) : A × B) • (((1, 0) : A × B) • y) = ((1, 0) : A × B) • y
    rw [smul_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  · intro h
    exact ⟨x, h⟩

theorem mem_prodSndSub {x : M} : x ∈ prodSndSub (A := A) (B := B) M ↔ ((0, 1) : A × B) • x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change ((0, 1) : A × B) • (((0, 1) : A × B) • y) = ((0, 1) : A × B) • y
    rw [smul_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  · intro h
    exact ⟨x, h⟩

theorem isCompl_prodFstSub_prodSndSub :
    IsCompl (prodFstSub (A := A) (B := B) M) (prodSndSub (A := A) (B := B) M) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : ((1, 0) : A × B) • x = x := mem_prodFstSub.mp hx
    have h2 : ((0, 1) : A × B) • x = x := mem_prodSndSub.mp hx'
    have : ((0, 0) : A × B) • x = x := by
      conv_lhs => rw [show ((0, 0) : A × B) = ((1, 0) : A × B) * ((0, 1) : A × B) by
        refine Prod.ext ?_ ?_ <;> simp]
      rw [← smul_smul, h2, h1]
    rw [show ((0, 0) : A × B) = 0 by refine Prod.ext ?_ ?_ <;> simp, zero_smul] at this
    exact this.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsum : ((1, 0) : A × B) • x + ((0, 1) : A × B) • x = x := by
      rw [← add_smul, show ((1, 0) : A × B) + ((0, 1) : A × B) = 1 by
        refine Prod.ext ?_ ?_ <;> simp, one_smul]
    rw [← hsum]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)

theorem prodFstSub_smul_self (x : prodFstSub (A := A) (B := B) M) :
    ((1, 0) : A × B) • x = x :=
  Subtype.ext (mem_prodFstSub.mp x.property)

theorem prodSndSub_smul_self (x : prodSndSub (A := A) (B := B) M) :
    ((0, 1) : A × B) • x = x :=
  Subtype.ext (mem_prodSndSub.mp x.property)

theorem finite_prodFstSub (hfin : Module.Finite (A × B) M) :
    Module.Finite (A × B) (prodFstSub (A := A) (B := B) M) :=
  Module.Finite.of_surjective (LinearMap.lsmul (A × B) M ((1, 0) : A × B)).rangeRestrict
    (LinearMap.surjective_rangeRestrict _)

theorem finite_prodSndSub (hfin : Module.Finite (A × B) M) :
    Module.Finite (A × B) (prodSndSub (A := A) (B := B) M) :=
  Module.Finite.of_surjective (LinearMap.lsmul (A × B) M ((0, 1) : A × B)).rangeRestrict
    (LinearMap.surjective_rangeRestrict _)

end Split

/-- **FGC is stable under binary products** (Shores–Wiegand §1; Brandal, LNM 723, Ch. I). -/
theorem IsFGCRing.prod {A B : Type u} [CommRing A] [CommRing B]
    (hA : IsFGCRing A) (hB : IsFGCRing B) : IsFGCRing (A × B) := by
  intro M _ _ hfin
  exact IsSumOfCyclics.of_isCompl' isCompl_prodFstSub_prodSndSub
    (isSumOfCyclics_of_fst hA prodFstSub_smul_self (finite_prodFstSub hfin))
    (isSumOfCyclics_of_snd hB prodSndSub_smul_self (finite_prodSndSub hfin))

end DartLean
