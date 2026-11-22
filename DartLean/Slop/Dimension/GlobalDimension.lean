module

public import DartLean.Slop.TauCetiBridge.Homological
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Socle.SocleNotDivisionRing

@[expose] public section

universe u

open CategoryTheory Limits Preadditive

namespace DartLean

/-!
# Global dimension and weak global dimension

DART's `DIM_000004` (global dimension) and `DIM_000005` (weak global dimension).  Global dimension
itself is Mathlib's `globalDimension` (`MathlibPRs.PR29558`), stated for an arbitrary `Ring`; this
file adds the characterizations DART needs.  Flat dimension is set up here.

## Main definitions

* `IsFlat R M` — flatness of a left module over an arbitrary `[Ring R]`, defined by Lazard's
  equational criterion.  `isFlat_iff_flat` : over a `CommRing` this is Mathlib's `Module.Flat`.
* `HasFlatDimensionLT n M` / `flatDimension M` / `weakGlobalDim R` (for an arbitrary `[Ring R]`) —
  `HasFlatDimensionLT n M` says `M` has a flat resolution of length `< n`, `flatDimension` is the
  corresponding `sInf`, and `weakGlobalDim R = ⨆ M, flatDimension M`.

## Main characterizations

* `globalDimension_eq_zero_iff` : for a nontrivial ring, `globalDimension R = 0 ↔
  IsSemisimpleRing R` (`P_5`).  Also `globalDimension_le_zero_iff` (`↔` every module projective)
  and `isSemisimpleRing_of_forall_projective`.
* `globalDimension_le_one_iff` : for an arbitrary ring, `globalDimension R ≤ 1 ↔ ∀ I : Ideal R,
  Module.Projective R I`, i.e. `IsLeftHereditaryRing R` (`P_70`).  This goes through Auslander's
  reduction to the cyclic modules, `globalDimension_le_natCast_of_quotients`, which in turn uses
  the `Ext`-form of Baer's criterion, `Mathlib.Algebra.Category.ModuleCat.Ext.Baer`, stated there
  for arbitrary rings.
* `weakGlobalDim_eq_zero_iff` : for an arbitrary nontrivial ring, `weakGlobalDim R = 0 ↔
  IsVonNeumannRegular R` (`P_14`), via `flat_of_vonNeumannRegular` and
  `vonNeumannRegular_of_forall_flat` (Lam, Theorem (4.21)); both halves go through the equational
  criterion, the first one via `exists_sum_mul_left_id_of_vonNeumannRegular`.
* `weakGlobalDim_le_globalDimension` : flat dimension is at most projective dimension.

The fourth standard characterization, `weakGlobalDim R ≤ 1 ↔` semihereditary (`P_71`), is **not**
proved here: the `←` direction needs "a submodule of a flat module over a semihereditary ring is
flat", which needs `Tor` and direct limits of flat modules.  (It is also not an equivalence in
general — `weakGlobalDim R ≤ 1` gives only that every f.g. ideal is *flat*; coherence is needed to
upgrade that to projective.)  What is available instead is `weakGlobalDim_le_globalDimension`,
which covers every genuinely hereditary ring.

## Packaged forms

`globalDimension_eq_one_of_hereditary`,
`weakGlobalDim_eq_one_of_hereditary_of_isDomain`,
`weakGlobalDim_eq_one_of_hereditary_of_not_isField`,
`weakGlobalDim_eq_zero_of_vonNeumannRegular`, plus the "not semisimple" suppliers
`not_isSemisimpleRing_of_isDomain_of_not_isField` and
`not_isSemisimpleRing_of_orthogonal_idempotents`.
-/

/-! ## Basic facts about `globalDimension`

`globalDimension.{v} R` (`MathlibPRs.PR29558`) is the supremum of the projective dimensions of all
left `R`-modules in `ModuleCat.{v} R`; throughout this file it is used at `v = u`, the universe of
`R` itself.  The *right* global dimension of `R` is `globalDimension.{u} Rᵐᵒᵖ`. -/

theorem globalDimension_ne_bot (R : Type u) [Ring R] [Nontrivial R] :
    globalDimension.{u} R ≠ ⊥ := by
  rw [Ne, globalDimension_eq_bot_iff]
  exact not_subsingleton R

/-- Zero is always a lower bound for the global dimension of a nontrivial ring. -/
theorem zero_le_globalDimension (R : Type u) [Ring R] [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ globalDimension.{u} R := by
  have h0 : projectiveDimension.{u} (ModuleCat.of R R) = 0 := by
    rw [projectiveDimension_eq_zero_iff]
    refine ⟨inferInstance, ?_⟩
    rw [ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton R
  exact h0 ▸ le_iSup (fun M : ModuleCat.{u} R ↦ projectiveDimension.{u} M) (ModuleCat.of R R)


/-! ## Characterization: global dimension `0` = semisimple -/

theorem globalDimension_le_zero_iff (R : Type u) [Ring R] :
    globalDimension.{u} R ≤ 0 ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M := by
  rw [← Nat.cast_zero (R := WithBot ℕ∞), globalDimension_le_iff]
  refine ⟨fun h M _ _ ↦ ?_, fun h M ↦ ?_⟩
  · have h1 := h (ModuleCat.of R M)
    have : CategoryTheory.Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr h1
    exact (IsProjective.iff_projective (R := R) M).mpr this
  · have : Module.Projective R M := h M
    exact (projective_iff_hasProjectiveDimensionLE_zero (M : ModuleCat.{u} R)).mp inferInstance

/-- If `R ⧸ I` is projective then the left ideal `I` is a direct summand of `R`. -/
theorem exists_isCompl_of_projective_quotient {R : Type u} [Ring R] (I : Ideal R)
    (hproj : Module.Projective R (R ⧸ I)) : ∃ J : Ideal R, IsCompl I J := by
  have : Module.Projective R (R ⧸ I) := hproj
  obtain ⟨s, hs⟩ := I.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr I.mkQ_surjective)
  have hsm : ∀ x : R, I.mkQ (s (I.mkQ x)) = I.mkQ x := fun x ↦
    congrFun (congrArg (fun t : (R ⧸ I) →ₗ[R] (R ⧸ I) ↦ (t : (R ⧸ I) → (R ⧸ I))) hs) (I.mkQ x)
  set g : R →ₗ[R] R := LinearMap.id - s ∘ₗ I.mkQ with hgdef
  have hg : ∀ x, g x ∈ I := by
    intro x
    have : I.mkQ (g x) = 0 := by
      simp only [hgdef, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp,
        Function.comp_apply, map_sub, hsm, sub_self]
    simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using this
  refine ⟨LinearMap.ker (g.codRestrict I hg), LinearMap.isCompl_of_proj (f := g.codRestrict I hg)
    fun x ↦ ?_⟩
  have hx : I.mkQ (x : R) = 0 := by
    simp [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, x.property]
  ext
  simp [hgdef, hx]


/-- If every left `R`-module is projective then `R` is semisimple. -/
theorem isSemisimpleRing_of_forall_projective (R : Type u) [Ring R]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M) :
    IsSemisimpleRing R :=
  (isSemisimpleModule_iff R R).mpr ⟨fun I ↦ exists_isCompl_of_projective_quotient I (h _)⟩

theorem globalDimension_eq_zero_iff (R : Type u) [Ring R] [Nontrivial R] :
    globalDimension.{u} R = 0 ↔ IsSemisimpleRing R := by
  refine ⟨fun h ↦ isSemisimpleRing_of_forall_projective R fun M _ _ ↦
    (globalDimension_le_zero_iff R).mp h.le M, fun h ↦ le_antisymm ?_ (zero_le_globalDimension R)⟩
  have := h
  rw [← tauCeti_globalDimension_eq]
  exact (TauCeti.globalDimension_eq_zero_of_isSemisimpleRing R).le


/-! ## The short exact sequence `0 → I → R → R ⧸ I → 0` -/

/-- The short complex `I ↪ R ↠ R ⧸ I` in `ModuleCat R`. -/
noncomputable def idealShortComplex {R : Type u} [Ring R] (I : Ideal R) :
    ShortComplex (ModuleCat.{u} R) where
  X₁ := ModuleCat.of R I
  X₂ := ModuleCat.of R R
  X₃ := ModuleCat.of R (R ⧸ I)
  f := ModuleCat.ofHom I.subtype
  g := ModuleCat.ofHom I.mkQ
  zero := by ext x; simp [x.property]

theorem idealShortComplex_shortExact {R : Type u} [Ring R] (I : Ideal R) :
    (idealShortComplex I).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
    Subtype.val_injective I.mkQ_surjective

/-- Over any ring, a left ideal `I` is projective as soon as `R ⧸ I` has projective
dimension `≤ 1`. -/
theorem projective_of_hasProjectiveDimensionLE_quotient {R : Type u} [Ring R] (I : Ideal R)
    (h : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 1) : Module.Projective R I := by
  have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R)))
  have := (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₁ 1 hR h
  exact (IsProjective.iff_projective (R := R) (I : Type u)).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mpr this)

/-- Over any ring, if a left ideal `I` is projective then `R ⧸ I` has projective dimension
`≤ 1`. -/
theorem hasProjectiveDimensionLE_quotient_of_projective {R : Type u} [Ring R] (I : Ideal R)
    (h : Module.Projective R I) : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 1 := by
  have h1 : CategoryTheory.Projective (ModuleCat.of R (I : Type u)) :=
    (IsProjective.iff_projective (R := R) (I : Type u)).mp h
  have : HasProjectiveDimensionLT (idealShortComplex I).X₁ 1 := by
    exact projective_iff_hasProjectiveDimensionLT_one.mp h1
  have hR0 : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R)))
  have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ (1 + 1) :=
    hasProjectiveDimensionLT_of_ge (idealShortComplex I).X₂ 1 2 (by norm_num)
  exact (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₃ 1 this hR


/-! ## Characterization: global dimension `≤ 1` = hereditary

The reduction of the global dimension to the cyclic modules `R ⧸ I` (Auslander's theorem) goes
through Baer's criterion in `Ext` form, `Mathlib.Algebra.Category.ModuleCat.Ext.Baer`
(mathlib PR #32058), which is stated for arbitrary `[Ring R]` (with `Ideal R` meaning *left*
ideals, as everywhere in this file). -/

/-- **Auslander's theorem**: the global dimension is computed by the cyclic modules `R ⧸ I`. -/
theorem globalDimension_le_natCast_of_quotients (R : Type u) [Ring R] (n : ℕ)
    (h : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{u} (R ⧸ I))) n) :
    globalDimension.{u} R ≤ n := by
  rw [← tauCeti_globalDimension_eq]
  exact ((TauCeti.globalDimension_le_tfae.{u} R n).out 3 1).mp h

/-- **`gl.dim R ≤ 1` iff `R` is left hereditary** (every left ideal is projective).
The right-hand side is definitionally `P_70.left R`. -/
theorem globalDimension_le_one_iff (R : Type u) [Ring R] :
    globalDimension.{u} R ≤ 1 ↔ ∀ I : Ideal R, Module.Projective R I := by
  rw [show (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) by simp]
  refine ⟨fun h I ↦ ?_, fun h ↦ globalDimension_le_natCast_of_quotients R 1 fun I ↦ ?_⟩
  · exact projective_of_hasProjectiveDimensionLE_quotient I
      ((globalDimension_le_iff R 1).mp h (ModuleCat.of R (R ⧸ I)))
  · have := hasProjectiveDimensionLE_quotient_of_projective I (h I)
    exact hasProjectiveDimensionLT_of_iso
      ((Shrink.linearEquiv R (R ⧸ I)).symm.toModuleIso) 2


/-! ## Flatness over a not-necessarily-commutative ring

Mathlib's `Module.Flat` is only available over commutative (semi)rings — generalizing flatness to
noncommutative rings is an explicit Mathlib TODO (see the header of
`Mathlib/RingTheory/Flat/Basic.lean`).  What *is* available noncommutatively is **Lazard's
equational criterion**: the predicate `Module.IsTrivialRelation` of
`Mathlib/RingTheory/Flat/EquationalCriterion.lean` never uses commutativity in its statement, only
in the proofs that tie it to `Module.Flat`.  So we take the criterion itself as the *definition* of
flatness for a left module over an arbitrary ring (`DartLean.IsFlat`), which is the standard
noncommutative statement (Lam, *Lectures on Modules and Rings*, Theorem 4.24), and check in
`isFlat_iff_flat` that it agrees with `Module.Flat` whenever `R` is commutative. -/

section IsFlat

variable {R : Type u} [Ring R]

/-- The proposition that the relation `∑ i, f i • x i = 0` in the left `R`-module `M` is *trivial*:
there are `y : Fin k → M` and `a : ι → Fin k → R` with `x i = ∑ j, a i j • y j` and
`∑ i, f i * a i j = 0`.

This is verbatim Mathlib's `Module.IsTrivialRelation`, with `[CommRing R]` relaxed to `[Ring R]`;
the two are definitionally equal (`isTrivialRelation_iff` below). -/
abbrev IsTrivialRelation {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι]
    (f : ι → R) (x : ι → M) : Prop :=
  ∃ (k : ℕ) (a : ι → Fin k → R) (y : Fin k → M),
    (∀ i, x i = ∑ j, a i j • y j) ∧ ∀ j, ∑ i, f i * a i j = 0

/-- A trivial relation may be produced with the auxiliary family `y` indexed by any `Fintype`. -/
theorem isTrivialRelation_of_fintype {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] {f : ι → R} {x : ι → M} {κ : Type*} [Fintype κ]
    (a : ι → κ → R) (y : κ → M) (hxa : ∀ i, x i = ∑ j, a i j • y j)
    (ha : ∀ j, ∑ i, f i * a i j = 0) : IsTrivialRelation f x := by
  classical
  set e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun i j ↦ a i (e.symm j), fun j ↦ y (e.symm j), fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hxa i, ← Equiv.sum_comp e.symm fun j ↦ a i j • y j]
  · exact ha _

/-- **Flatness of a left module over an arbitrary ring**, defined by Lazard's equational criterion:
every relation `∑ i, f i • x i = 0` in `M` is trivial.  Over a commutative ring this is Mathlib's
`Module.Flat` (`isFlat_iff_flat`). -/
def IsFlat (R : Type u) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ {l : ℕ} {f : Fin l → R} {x : Fin l → M}, ∑ i, f i • x i = 0 → IsTrivialRelation f x

theorem isFlat_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsFlat R M := by
  intro l f x _
  exact ⟨0, fun _ j ↦ j.elim0, Fin.elim0, fun i ↦ Subsingleton.elim _ _, fun j ↦ j.elim0⟩

theorem IsFlat.of_linearEquiv {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (h : IsFlat R M) (e : M ≃ₗ[R] N) : IsFlat R N := by
  intro l f x hx
  have hx' : ∑ i, f i • e.symm (x i) = 0 := by
    have : e.symm (∑ i, f i • x i) = 0 := by rw [hx, map_zero]
    simpa using this
  obtain ⟨k, a, y, hxa, ha⟩ := h hx'
  refine ⟨k, a, fun j ↦ e (y j), fun i ↦ ?_, ha⟩
  simpa using congrArg e (hxa i)

/-- Flatness passes to retracts (in particular to direct summands). -/
theorem IsFlat.of_retract {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (h : IsFlat R N) (p : M →ₗ[R] N) (q : N →ₗ[R] M) (hpq : ∀ m, q (p m) = m) :
    IsFlat R M := by
  intro l f x hx
  have hx' : ∑ i, f i • p (x i) = 0 := by
    have : p (∑ i, f i • x i) = 0 := by rw [hx, map_zero]
    simpa using this
  obtain ⟨k, a, y, hxa, ha⟩ := h hx'
  refine ⟨k, a, fun j ↦ q (y j), fun i ↦ ?_, ha⟩
  simpa [hpq] using congrArg q (hxa i)

/-- **Free modules are flat.**  Given a relation `∑ i, f i • x i = 0` in `ι →₀ R`, take for `y` the
basis vectors indexed by the (finite) union of the supports of the `x i`; the required identity
`∑ i, f i * a i j = 0` is exactly the relation evaluated at the `j`-th coordinate. -/
theorem isFlat_finsupp (ι : Type*) : IsFlat R (ι →₀ R) := by
  classical
  intro l f x hx
  set S : Finset ι := Finset.univ.biUnion fun i ↦ (x i).support
  refine isTrivialRelation_of_fintype (κ := ↥S) (fun i j ↦ x i (j : ι))
    (fun j ↦ Finsupp.single (j : ι) (1 : R)) (fun i ↦ ?_) (fun j ↦ ?_)
  · have hsub : (x i).support ⊆ S := fun t ht ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩
    rw [Finset.sum_coe_sort S fun t ↦ x i t • Finsupp.single t (1 : R)]
    simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← Finsupp.sum_of_support_subset (x i) hsub _ fun t _ ↦ Finsupp.single_zero t]
    exact (Finsupp.sum_single (x i)).symm
  · simpa using congrArg (fun g : ι →₀ R ↦ g (j : ι)) hx

/-- **Projective modules are flat**: a projective module is a retract of a free module. -/
theorem isFlat_of_projective (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Projective R M] : IsFlat R M := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R M›
  exact IsFlat.of_retract (isFlat_finsupp (R := R) M) s (Finsupp.linearCombination R id) hs

end IsFlat

/-! ## Weak global dimension

`HasFlatDimensionLT n M` says that `M` admits a flat resolution of length `< n`, which is the
standard definition of "flat dimension `< n`".  Flatness of the terms is `DartLean.IsFlat`, which
for a commutative ring is `Module.Flat` (`isFlat_iff_flat`, `hasFlatDimensionLT_one_iff`). -/

variable {R : Type u} [Ring R]

/-- `HasFlatDimensionLT n M`: the module `M` admits a flat resolution of length `< n`,
i.e. its flat dimension is `< n`. -/
def HasFlatDimensionLT : ℕ → ModuleCat.{u} R → Prop
  | 0, M => IsZero M
  | (n + 1), M => ∃ (F : ModuleCat.{u} R) (f : F ⟶ M), IsFlat R F ∧ Epi f ∧
      HasFlatDimensionLT n (kernel f)

theorem hasFlatDimensionLT_succ (n : ℕ) (M : ModuleCat.{u} R)
    (h : HasFlatDimensionLT n M) : HasFlatDimensionLT (n + 1) M := by
  induction n generalizing M with
  | zero =>
    have hs : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
    exact ⟨M, 𝟙 M, isFlat_of_subsingleton _, inferInstance,
      (isZero_zero _).of_iso (kernel.ofMono (𝟙 M))⟩
  | succ n ih =>
    obtain ⟨F, f, hF, hf, hk⟩ := h
    exact ⟨F, f, hF, hf, ih _ hk⟩

theorem hasFlatDimensionLT_of_ge (M : ModuleCat.{u} R) (i j : ℕ) (hij : i ≤ j)
    (h : HasFlatDimensionLT i M) : HasFlatDimensionLT j M := by
  induction j with
  | zero => simpa [Nat.le_zero.mp hij] using h
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact hasFlatDimensionLT_succ j M (ih (by omega))
    · exact (le_antisymm hij hge) ▸ h

/-- The flat dimension of an `R`-module. -/
noncomputable def flatDimension (M : ModuleCat.{u} R) : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∀ (i : ℕ), n < i → HasFlatDimensionLT i M}

theorem flatDimension_lt_iff {M : ModuleCat.{u} R} {n : ℕ} :
    flatDimension M < n ↔ HasFlatDimensionLT n M := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_lt_iff.2 ?_⟩
  · have hm : flatDimension M ∈ {d : WithBot ℕ∞ | ∀ (i : ℕ), d < i → HasFlatDimensionLT i M} :=
      csInf_mem ⟨⊤, by simp⟩
    exact hm _ h
  · obtain _ | n := n
    · exact ⟨⊥, fun i _ ↦ hasFlatDimensionLT_of_ge M 0 i (by simp) h, by decide⟩
    · exact ⟨n, fun i hi ↦ hasFlatDimensionLT_of_ge M (n + 1) i (by simpa using hi) h,
        by simp [ENat.WithBot.lt_add_one_iff]⟩

theorem flatDimension_le_iff (M : ModuleCat.{u} R) (n : ℕ) :
    flatDimension M ≤ n ↔ HasFlatDimensionLT (n + 1) M := by
  simp [← flatDimension_lt_iff, ← ENat.WithBot.lt_add_one_iff]

/-- The **weak global dimension** of a ring: the supremum of the flat dimensions of
all left `R`-modules. -/
noncomputable def weakGlobalDim (R : Type u) [Ring R] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} R), flatDimension M

theorem weakGlobalDim_le_natCast_iff (R : Type u) [Ring R] (n : ℕ) :
    weakGlobalDim R ≤ n ↔ ∀ M : ModuleCat.{u} R, HasFlatDimensionLT (n + 1) M := by
  simp [weakGlobalDim, flatDimension_le_iff]

theorem hasFlatDimensionLT_one_iff' (M : ModuleCat.{u} R) :
    HasFlatDimensionLT 1 M ↔ IsFlat R M := by
  refine ⟨fun ⟨F, f, hF, hf, hk⟩ ↦ ?_, fun h ↦ ⟨M, 𝟙 M, h, inferInstance, ?_⟩⟩
  · have : Mono f := mono_of_isZero_kernel f hk
    have : IsIso f := isIso_of_mono_of_epi f
    exact hF.of_linearEquiv (asIso f).toLinearEquiv
  · exact (isZero_zero _).of_iso (kernel.ofMono (𝟙 M))

/-! ### Agreement with `Module.Flat` over a commutative ring -/

section CommRing

variable {R : Type u} [CommRing R]

/-- `DartLean.IsTrivialRelation` is definitionally Mathlib's `Module.IsTrivialRelation`. -/
theorem isTrivialRelation_iff {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι]
    (f : ι → R) (x : ι → M) : IsTrivialRelation f x ↔ Module.IsTrivialRelation f x := Iff.rfl

/-- **Over a commutative ring `IsFlat` is `Module.Flat`.**  This is exactly Lazard's equational
criterion, `Module.Flat.iff_forall_isTrivialRelation`. -/
theorem isFlat_iff_flat (M : Type*) [AddCommGroup M] [Module R M] :
    IsFlat R M ↔ Module.Flat R M :=
  Module.Flat.iff_forall_isTrivialRelation.symm

theorem hasFlatDimensionLT_one_iff (M : ModuleCat.{u} R) :
    HasFlatDimensionLT 1 M ↔ Module.Flat R M :=
  (hasFlatDimensionLT_one_iff' M).trans (isFlat_iff_flat M)

end CommRing


theorem flatDimension_eq_bot_iff (M : ModuleCat.{u} R) :
    flatDimension M = ⊥ ↔ IsZero M := by
  rw [show (IsZero M ↔ HasFlatDimensionLT 0 M) from Iff.rfl, ← flatDimension_lt_iff,
    Nat.cast_zero, ← WithBot.lt_coe_bot, bot_eq_zero', WithBot.coe_zero]

theorem zero_le_flatDimension (M : ModuleCat.{u} R) (h : ¬ IsZero M) :
    (0 : WithBot ℕ∞) ≤ flatDimension M := by
  refine not_lt.mp fun hlt ↦ h ?_
  rw [← flatDimension_eq_bot_iff]
  rwa [show (0 : WithBot ℕ∞) = ((⊥ : ℕ∞) : WithBot ℕ∞) by simp, WithBot.lt_coe_bot] at hlt

theorem zero_le_weakGlobalDim (R : Type u) [Ring R] [Nontrivial R] :
    (0 : WithBot ℕ∞) ≤ weakGlobalDim R :=
  le_trans (zero_le_flatDimension (ModuleCat.of R R)
      (by rw [ModuleCat.isZero_iff_subsingleton]; exact not_subsingleton R))
    (le_iSup (fun M : ModuleCat.{u} R ↦ flatDimension M) (ModuleCat.of R R))

/-! ## Characterization: weak global dimension `0` = von Neumann regular -/

theorem weakGlobalDim_le_zero_iff (R : Type u) [Ring R] :
    weakGlobalDim R ≤ 0 ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M], IsFlat R M := by
  rw [← Nat.cast_zero (R := WithBot ℕ∞), weakGlobalDim_le_natCast_iff]
  exact ⟨fun h M _ _ ↦ (hasFlatDimensionLT_one_iff' (ModuleCat.of R M)).mp (h _),
    fun h M ↦ (hasFlatDimensionLT_one_iff' M).mpr (h M)⟩

/-- One inductive step of `exists_sum_mul_left_id_of_vonNeumannRegular`.

Given `p` acting as a left identity on some set of elements and one further element `a`, the
element `q := p + a * w - p * (a * w)` with `w := u * (1 - p)`, where `u` is a von Neumann weak
inverse of `a - p * a`, is again a left identity on that set *and* on `a`.  (This is the usual
"correct the new generator against the old idempotent" step; note `q - p ∈ a * R + p * R`, which
is what keeps `q` inside the right ideal generated by the elements.) -/
private theorem vonNeumannRegular_left_id_step {R : Type u} [Ring R] (hreg : IsVonNeumannRegular R)
    (p a : R) : ∃ w : R, (p + a * w - p * (a * w)) * a = a ∧
      ∀ x : R, p * x = x → (p + a * w - p * (a * w)) * x = x := by
  obtain ⟨u, hu⟩ := hreg (a - p * a)
  refine ⟨u * (1 - p), ?_, fun x hx ↦ ?_⟩
  · have h2 : (p + a * (u * (1 - p)) - p * (a * (u * (1 - p)))) * a
        = p * a + (a - p * a) * u * (a - p * a) := by noncomm_ring
    rw [h2, ← hu]
    abel
  · have h3 : (p + a * (u * (1 - p)) - p * (a * (u * (1 - p)))) * x
        = p * x + (a - p * a) * u * (x - p * x) := by noncomm_ring
    rw [h3, hx, sub_self, mul_zero, add_zero]

/-- **A finite tuple over a von Neumann regular ring has a common left identity lying in the right
ideal it generates**: for `f : Fin n → R` there are `c : Fin n → R` with
`(∑ i, f i * c i) * f j = f j` for every `j`.

Equivalently (and this is the classical statement): every finitely generated *right* ideal of a
von Neumann regular ring is generated by an idempotent — the mirror image of
`exists_idempotent_gen_of_vonNeumannRegular`, in the explicit "coefficients" form that the
equational criterion for flatness wants.  The proof is the same induction, absorbing one new
coefficient at a time (`vonNeumannRegular_left_id_step`). -/
theorem exists_sum_mul_left_id_of_vonNeumannRegular {R : Type u} [Ring R]
    (hreg : IsVonNeumannRegular R) (n : ℕ) (f : Fin n → R) :
    ∃ c : Fin n → R, ∀ j, (∑ i, f i * c i) * f j = f j := by
  induction n with
  | zero => exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨c', hc'⟩ := ih (fun i ↦ f i.castSucc)
    have hp : ∀ j : Fin n, (∑ i : Fin n, f i.castSucc * c' i) * f j.castSucc = f j.castSucc := hc'
    obtain ⟨w, hwa, hwx⟩ :=
      vonNeumannRegular_left_id_step hreg (∑ i : Fin n, f i.castSucc * c' i) (f (Fin.last n))
    refine ⟨Fin.snoc (α := fun _ ↦ R) (fun i ↦ c' i - c' i * (f (Fin.last n) * w)) w, fun j ↦ ?_⟩
    have h1 : ∀ i : Fin n, f i.castSucc * (c' i - c' i * (f (Fin.last n) * w))
        = f i.castSucc * c' i - f i.castSucc * c' i * (f (Fin.last n) * w) := fun i ↦ by
      noncomm_ring
    have key : (∑ i : Fin (n + 1), f i *
          Fin.snoc (α := fun _ ↦ R) (fun i : Fin n ↦ c' i - c' i * (f (Fin.last n) * w)) w i)
        = (∑ i : Fin n, f i.castSucc * c' i) + f (Fin.last n) * w
          - (∑ i : Fin n, f i.castSucc * c' i) * (f (Fin.last n) * w) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, ← Finset.sum_mul]
      abel
    rw [key]
    induction j using Fin.lastCases with
    | last => exact hwa
    | cast k => exact hwx _ (hp k)

/-- **Over a von Neumann regular ring every left module is flat.**

Lam, *Lectures on Modules and Rings* (GTM 189), Theorem (4.21), pp. 128–129: for any ring `R`,
`R` is von Neumann regular iff every (right, here: left) `R`-module is flat.  Lam's proof of this
direction splits `P ⊗ 𝔄 → P ⊗ R`; since `Module.Flat` and the tensor product over a noncommutative
ring are unavailable, the proof here is the direct equational-criterion one.  Given a relation
`∑ i, f i • x i = 0`, take `c` with `q := ∑ i, f i * c i` a left identity for all the `f j`
(`exists_sum_mul_left_id_of_vonNeumannRegular`) and use the rank-one correction
`a i j := δ i j - c i * f j`, with `y := x`: then `∑ j, a i j • x j = x i - c i • 0 = x i` by the
given relation, and `∑ i, f i * a i j = f j - q * f j = 0` by the choice of `c`. -/
theorem flat_of_vonNeumannRegular {R : Type u} [Ring R] (h : IsVonNeumannRegular R)
    (M : Type*) [AddCommGroup M] [Module R M] : IsFlat R M := by
  classical
  intro l f x hx
  obtain ⟨c, hc⟩ := exists_sum_mul_left_id_of_vonNeumannRegular h l f
  refine ⟨l, fun i j ↦ (if i = j then 1 else 0) - c i * f j, x, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsplit : ∑ j, ((if i = j then (1 : R) else 0) - c i * f j) • x j
        = (∑ j, (if i = j then (1 : R) else 0) • x j) - ∑ j, (c i * f j) • x j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
    have hA : ∑ j, (if i = j then (1 : R) else 0) • x j = x i := by
      simp [ite_smul]
    have hB : ∑ j, (c i * f j) • x j = c i • ∑ j, f j • x j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
    rw [hsplit, hA, hB, hx, smul_zero, sub_zero]
  · have hsplit : ∑ i, f i * ((if i = j then (1 : R) else 0) - c i * f j)
        = (∑ i, f i * (if i = j then (1 : R) else 0)) - (∑ i, f i * c i) * f j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by noncomm_ring
    rw [hsplit]
    have hA : ∑ i, f i * (if i = j then (1 : R) else 0) = f j := by
      simp [mul_ite]
    rw [hA, hc j, sub_self]

theorem weakGlobalDim_eq_zero_of_vonNeumannRegular {R : Type u} [Ring R] [Nontrivial R]
    (h : IsVonNeumannRegular R) : weakGlobalDim R = 0 :=
  le_antisymm ((weakGlobalDim_le_zero_iff R).mpr fun M _ _ ↦ flat_of_vonNeumannRegular h M)
    (zero_le_weakGlobalDim R)


/-- **The converse of `flat_of_vonNeumannRegular`**: if every left `R`-module is flat then `R` is
von Neumann regular.  This is the remaining direction of Lam, *Lectures on Modules and Rings*
(GTM 189), Theorem (4.21), pp. 128–129, again proved through the equational criterion rather than
through tensor products (Lam's (3) ⟹ (1) uses only the *cyclic* modules, and so does this).

For `a : R` apply flatness of the cyclic module `R ⧸ R∙a` to the length-one relation
`a • [1] = [a] = 0`: it produces `b j : R` and `y j : R ⧸ R∙a` with `[1] = ∑ j, b j • y j` and
`a * b j = 0`.  Lifting `y j` to `r j : R` gives `1 - ∑ j, b j * r j ∈ R∙a`, say `= s * a`, and
multiplying on the left by `a` kills every `a * b j`, leaving `a = a * s * a`. -/
theorem vonNeumannRegular_of_forall_flat {R : Type u} [Ring R]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], IsFlat R M) :
    IsVonNeumannRegular R := by
  classical
  intro a
  set I : Ideal R := Ideal.span {a} with hI
  have hflat : IsFlat R (R ⧸ I) := h _
  have hmk : a • (I.mkQ 1) = (0 : R ⧸ I) := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hI ▸ Ideal.mem_span_singleton_self a)
  have hrel : ∑ _i : Fin 1, a • (I.mkQ 1) = (0 : R ⧸ I) := by
    simp only [hmk, Finset.sum_const_zero]
  obtain ⟨k, b, y, hxy, hfb⟩ := hflat (f := fun _ ↦ a) (x := fun _ ↦ I.mkQ 1) hrel
  have hb : ∀ j, a * b 0 j = 0 := fun j ↦ by simpa using hfb j
  have h0 : I.mkQ (1 : R) = ∑ j, b 0 j • y j := hxy 0
  choose r hr using fun j ↦ Submodule.Quotient.mk_surjective I (y j)
  have h1 : I.mkQ (1 : R) = I.mkQ (∑ j, b 0 j * r j) := by
    rw [h0, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← hr j, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  have hmem : (1 - ∑ j, b 0 j * r j) ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h1, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hI ▸ hmem)
  have hkey : a * (1 - ∑ j, b 0 j * r j) = a := by
    have hz : a * ∑ j, b 0 j * r j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← mul_assoc, hb j, zero_mul]
    rw [mul_sub, hz, sub_zero, mul_one]
  exact ⟨s, by rw [mul_assoc, hs, hkey]⟩

theorem weakGlobalDim_eq_zero_iff (R : Type u) [Ring R] [Nontrivial R] :
    weakGlobalDim R = 0 ↔ IsVonNeumannRegular R :=
  ⟨fun h ↦ vonNeumannRegular_of_forall_flat fun M _ _ ↦ (weakGlobalDim_le_zero_iff R).mp h.le M,
    weakGlobalDim_eq_zero_of_vonNeumannRegular⟩


/-! ## Comparison: `weak gl.dim ≤ gl.dim` -/

theorem hasFlatDimensionLT_of_hasProjectiveDimensionLT (n : ℕ) (M : ModuleCat.{u} R)
    (h : HasProjectiveDimensionLT M n) : HasFlatDimensionLT n M := by
  induction n generalizing M with
  | zero => exact (hasProjectiveDimensionLT_zero_iff_isZero M).mp h
  | succ n ih =>
    match n, ih with
    | 0, _ =>
      have hp : CategoryTheory.Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr h
      have : Module.Projective R M := inferInstance
      exact (hasFlatDimensionLT_one_iff' M).mpr (isFlat_of_projective _)
    | (n + 1), ih =>
      obtain ⟨P⟩ := EnoughProjectives.presentation (C := ModuleCat.{u} R) M
      have hSE : (ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)).ShortExact :=
        { exact := ShortComplex.exact_kernel P.f }
      have hP0 : HasProjectiveDimensionLT P.p 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp P.projective
      have hP : HasProjectiveDimensionLT P.p (n + 1) :=
        hasProjectiveDimensionLT_of_ge P.p 1 (n + 1) (by omega)
      have hk : HasProjectiveDimensionLT (kernel P.f) (n + 1) :=
        hSE.hasProjectiveDimensionLT_X₁ (n + 1) hP h
      have : Module.Projective R P.p := inferInstance
      exact ⟨P.p, P.f, isFlat_of_projective _, P.epi, ih (kernel P.f) hk⟩

theorem flatDimension_le_projectiveDimension (M : ModuleCat.{u} R) :
    flatDimension M ≤ projectiveDimension.{u} M :=
  sInf_le fun i hi ↦ hasFlatDimensionLT_of_hasProjectiveDimensionLT i M
    (projectiveDimension_lt_iff.mp hi)

theorem weakGlobalDim_le_globalDimension (R : Type u) [Ring R] :
    weakGlobalDim R ≤ globalDimension.{u} R :=
  iSup_mono fun M ↦ flatDimension_le_projectiveDimension M

/-! ## Lower bounds on the weak global dimension -/

theorem weakGlobalDim_ne_zero_of_not_flat {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (h : ¬ Module.Flat R M) : weakGlobalDim R ≠ 0 :=
  fun hw ↦ h ((isFlat_iff_flat M).mp ((weakGlobalDim_le_zero_iff R).mp hw.le M))

/-- A domain with a nonzero nonunit is not von Neumann regular, in the strong form needed
here: its weak global dimension is nonzero. -/
theorem weakGlobalDim_ne_zero_of_isDomain {R : Type u} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) : weakGlobalDim R ≠ 0 := by
  refine weakGlobalDim_ne_zero_of_not_flat (R ⧸ Ideal.span ({a} : Set R)) fun hflat ↦ hu ?_
  have hreg : IsSMulRegular (R ⧸ Ideal.span ({a} : Set R)) a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  have h1 : a • (Submodule.Quotient.mk (p := Ideal.span ({a} : Set R)) (1 : R)) = a • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simp [Ideal.mem_span_singleton_self a])
  have h2 := hreg h1
  have : (1 : R) ∈ Ideal.span ({a} : Set R) := (Submodule.Quotient.mk_eq_zero _).mp h2
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp this)

/-! ## Packaging the value `1` -/

theorem one_le_of_zero_le_of_ne_zero {x : WithBot ℕ∞} (h0 : (0 : WithBot ℕ∞) ≤ x)
    (hne : x ≠ 0) : (1 : WithBot ℕ∞) ≤ x := by
  induction x with
  | bot => simp at h0
  | coe y =>
    induction y with
    | top => simp
    | coe n =>
      have hn : n ≠ 0 := by rintro rfl; exact hne (by simp)
      have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      exact_mod_cast this

theorem globalDimension_eq_one_of_hereditary (R : Type u) [Ring R] [Nontrivial R]
    (hher : ∀ I : Ideal R, Module.Projective R I) (hns : ¬ IsSemisimpleRing R) :
    globalDimension.{u} R = 1 :=
  le_antisymm ((globalDimension_le_one_iff R).mpr hher)
    (one_le_of_zero_le_of_ne_zero (zero_le_globalDimension R)
      (fun h ↦ hns ((globalDimension_eq_zero_iff R).mp h)))

theorem weakGlobalDim_eq_one (R : Type u) [Ring R] [Nontrivial R]
    (h1 : weakGlobalDim R ≤ 1) (h0 : weakGlobalDim R ≠ 0) : weakGlobalDim R = 1 :=
  le_antisymm h1 (one_le_of_zero_le_of_ne_zero (zero_le_weakGlobalDim R) h0)

/-- Hereditary (`gl.dim ≤ 1`) plus a nonzero nonunit in a domain pins the weak global
dimension at `1`. -/
theorem weakGlobalDim_eq_one_of_hereditary_of_isDomain (R : Type u) [CommRing R] [IsDomain R]
    (hher : ∀ I : Ideal R, Module.Projective R I) {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    weakGlobalDim R = 1 :=
  weakGlobalDim_eq_one R
    (le_trans (weakGlobalDim_le_globalDimension R) ((globalDimension_le_one_iff R).mpr hher))
    (weakGlobalDim_ne_zero_of_isDomain ha hu)

/-! ## Domains: ruling out dimension `0` -/

theorem isField_of_vonNeumannRegular_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (h : IsVonNeumannRegular R) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, hb⟩ := h a
  refine ⟨b, ?_⟩
  have hz : a * (a * b - 1) = 0 := by linear_combination -hb
  rcases mul_eq_zero.mp hz with h' | h'
  · exact absurd h' ha
  · linear_combination h'

theorem not_isField_of_ringKrullDim_eq_one {R : Type u} [CommRing R]
    (h : ringKrullDim R = 1) : ¬ IsField R := fun hf ↦ by
  rw [ringKrullDim_eq_zero_of_isField hf] at h
  exact zero_ne_one h

theorem not_isSemisimpleRing_of_isDomain_of_not_isField {R : Type u} [CommRing R] [IsDomain R]
    (hf : ¬ IsField R) : ¬ IsSemisimpleRing R := fun _hss ↦
  hf (isField_of_vonNeumannRegular_of_isDomain (isVonNeumannRegular_of_isSemisimpleRing R))

/-- **`weak gl.dim = 1` for a hereditary commutative domain that is not a field.** -/
theorem weakGlobalDim_eq_one_of_hereditary_of_not_isField (R : Type u) [CommRing R] [IsDomain R]
    (hher : ∀ I : Ideal R, Module.Projective R I) (hf : ¬ IsField R) : weakGlobalDim R = 1 := by
  obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit_of_not_isField hf
  exact weakGlobalDim_eq_one_of_hereditary_of_isDomain R hher ha hu

/-- **A commutative ring with an infinite orthogonal family of nonzero idempotents is not
semisimple**, because a semisimple ring is Noetherian while the ideals `(e₀, …, eₙ₋₁)` form a
strictly increasing chain. -/
theorem not_isSemisimpleRing_of_orthogonal_idempotents {R : Type u} [CommRing R]
    (e : ℕ → R) (hne : ∀ n, e n ≠ 0) (hidem : ∀ n, e n * e n = e n)
    (horth : ∀ m n, m ≠ n → e m * e n = 0) : ¬ IsSemisimpleRing R := by
  intro hss
  have hnoeth : IsNoetherianRing R := inferInstance
  set I : ℕ →o Ideal R :=
    ⟨fun n ↦ Ideal.span (e '' Set.Iio n),
      fun m n hmn ↦ Ideal.span_mono (Set.image_mono fun x hx ↦ lt_of_lt_of_le hx hmn)⟩ with hI
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hnoeth) I
  have hmem : e n ∈ I (n + 1) := Ideal.subset_span ⟨n, by simp, rfl⟩
  rw [← hn (n + 1) (by omega)] at hmem
  have hkill : ∀ y ∈ Ideal.span (e '' Set.Iio n), e n * y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact horth n k (by simp only [Set.mem_Iio] at hk; omega)
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, hx, hy]
    | smul a x _ hx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm (e n) a, mul_assoc, hx, mul_zero]
  exact hne n (by rw [← hidem n]; exact hkill _ hmem)

/-! ## Bézout domains: weak global dimension `≤ 1`

This is the only available route to `weakGlobalDim ≤ 1` for a **non-Noetherian** Prüfer-type ring,
where the hereditary route through `weakGlobalDim_le_globalDimension` is unavailable (a hereditary
domain is Dedekind, hence Noetherian). -/

/-- **A Bézout domain has weak global dimension at most `1`.**  Every module `M` is a quotient of
the free module `M →₀ R`, and the kernel of `(M →₀ R) ↠ M` is a submodule of a free module, hence
torsion free; over a Bézout domain torsion free implies flat
(`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`, Stacks 0539), so
`0 → K → (M →₀ R) → M → 0` is a flat resolution of length `1`. -/
theorem weakGlobalDim_le_one_of_isBezout (R : Type u) [CommRing R] [IsDomain R] [IsBezout R] :
    weakGlobalDim R ≤ 1 := by
  have hcast : ((1 : ℕ) : WithBot ℕ∞) = 1 := by norm_num
  rw [← hcast, weakGlobalDim_le_natCast_iff]
  intro M
  refine ⟨ModuleCat.of R (M →₀ R),
    ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)), isFlat_finsupp _, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.linearCombination_id_surjective R M
  · rw [hasFlatDimensionLT_one_iff, Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact Function.Injective.moduleIsTorsionFree
      (kernel.ι (ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)))).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
      (fun r m ↦ map_smul _ r m)

/-- A Bézout domain that is not a field has weak global dimension exactly `1`. -/
theorem weakGlobalDim_eq_one_of_isBezout_of_not_isField (R : Type u) [CommRing R] [IsDomain R]
    [IsBezout R] (hf : ¬ IsField R) : weakGlobalDim R = 1 := by
  obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit_of_not_isField hf
  exact weakGlobalDim_eq_one R (weakGlobalDim_le_one_of_isBezout R)
    (weakGlobalDim_ne_zero_of_isDomain ha hu)

end DartLean
