module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

@[expose] public section

universe u

namespace DartLean

open CategoryTheory ModuleCat CategoryTheory.ShortComplex

/-! # Restriction of scalars along a **surjective** ring map

Let `π : R →+* S` be a surjective ring homomorphism and write `F = restrictScalars π` for the
functor that regards an `S`-module as an `R`-module through `π`.  Because `π` is surjective, `F`
is **full** (`ofRestrictScalarsHom`): an `R`-linear map between `S`-modules is automatically
`S`-linear, since every `s : S` is some `π r`.  Together with faithfulness (already in Mathlib)
this makes `F` fully faithful, and it immediately gives that `F` **reflects projectivity**
(`projective_of_restrictScalars`).

This is the reflection half of S. U. Chase, *A generalization of the ring of triangular matrices*,
Nagoya Math. J. **18** (1961) 13–25, **Theorem 2.1** p. 14, which states that for
an idempotent `e` of a ring `T` with `(1 - e) * T * e = 0` and `S = eTe`, restriction of scalars
along `T ↠ S` satisfies `pd_T (F A) = pd_S A`.  Chase argues via the functor `U = e • (-)` with
`U ∘ F ≅ 𝟭`; surjectivity of `π` is all that is really used, and holds for any ring epimorphism
onto a quotient, so nothing about idempotents is needed here.

The *other* half of Chase's theorem — that `F` **preserves** projectivity — is not automatic: it
needs `F S` to be `R`-projective, which in Chase's situation holds because `F S ≅ Te` is a direct
summand of `T`.  That hypothesis is supplied at the use site. -/

variable {R S : Type u} [Ring R] [Ring S] {π : R →+* S}

/-- **Restriction of scalars along a surjective ring map is full**: an `R`-linear map between
`S`-modules regarded as `R`-modules through `π` is already `S`-linear. -/
noncomputable def ofRestrictScalarsHom (hπ : Function.Surjective π) {X Y : ModuleCat.{u} S}
    (f : (restrictScalars π).obj X ⟶ (restrictScalars π).obj Y) : X ⟶ Y :=
  ModuleCat.ofHom
    { toFun := fun x => f (show (restrictScalars π).obj X from x)
      map_add' := fun x y => f.hom.map_add x y
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := hπ s
        exact f.hom.map_smul r x }

@[simp]
theorem ofRestrictScalarsHom_apply (hπ : Function.Surjective π) {X Y : ModuleCat.{u} S}
    (f : (restrictScalars π).obj X ⟶ (restrictScalars π).obj Y) (x : X) :
    ofRestrictScalarsHom hπ f x = f (show (restrictScalars π).obj X from x) :=
  rfl

@[simp]
theorem map_ofRestrictScalarsHom (hπ : Function.Surjective π) {X Y : ModuleCat.{u} S}
    (f : (restrictScalars π).obj X ⟶ (restrictScalars π).obj Y) :
    (restrictScalars π).map (ofRestrictScalarsHom hπ f) = f := by
  ext x
  rfl

/-- **Restriction of scalars along a surjective ring map reflects projectivity** (Chase, Thm 2.1,
reflection half): if `X` is projective as an `R`-module through `π`, it is projective over `S`. -/
theorem projective_of_restrictScalars (hπ : Function.Surjective π) {X : ModuleCat.{u} S}
    (h : Projective ((restrictScalars π).obj X)) : Projective X where
  factors {E Y} f e he := by
    have he' : Epi ((restrictScalars π).map e) := by
      rw [ModuleCat.epi_iff_surjective] at he ⊢
      exact he
    obtain ⟨g, hg⟩ := h.factors ((restrictScalars π).map f) ((restrictScalars π).map e)
    refine ⟨ofRestrictScalarsHom hπ g, ?_⟩
    apply (restrictScalars π).map_injective
    simpa using hg

/-- **Restriction of scalars preserves short exact sequences.**

Mathlib proves this only for *commutative* rings: `ModuleCat.restrictScalars_map_exact` and the
`PreservesFiniteLimits`/`PreservesFiniteColimits` instances in
`Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact` all carry `[CommRing R] [CommRing R']`.
Nothing about commutativity is used — restriction of scalars does not change the underlying
functions — so the general statement is recorded here. -/
theorem shortExact_map_restrictScalars {C : ShortComplex (ModuleCat.{u} S)} (h : C.ShortExact) :
    (C.map (restrictScalars π)).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp h.exact)
    h.moduleCat_injective_f h.moduleCat_surjective_g

/-! ## Free presentations -/

/-- The free presentation `0 → ker (lc) → (X →₀ R) → X → 0` of a module. -/
noncomputable def freePres {R : Type u} [Ring R] (X : ModuleCat.{u} R) :
    ShortComplex (ModuleCat.{u} R) where
  X₁ := ModuleCat.of R (LinearMap.ker (Finsupp.linearCombination R (id : X → X)))
  X₂ := ModuleCat.of R ((X : Type u) →₀ R)
  X₃ := X
  f := ModuleCat.ofHom (LinearMap.ker (Finsupp.linearCombination R (id : X → X))).subtype
  g := ModuleCat.ofHom (Finsupp.linearCombination R (id : X → X))
  zero := by ext x; exact x.property

theorem freePres_shortExact {R : Type u} [Ring R] (X : ModuleCat.{u} R) :
    (freePres X).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective ?_
  · exact LinearMap.exact_subtype_ker_map _
  · exact Finsupp.linearCombination_surjective (M := (X : Type u)) R Function.surjective_id

instance freePres_projective_X₂ {R : Type u} [Ring R] (X : ModuleCat.{u} R) :
    Projective (freePres X).X₂ :=
  (IsProjective.iff_projective (R := R) _).mp inferInstance

/-- A `Finsupp` of copies of a projective module is projective.  (Mathlib has the `DFinsupp`
version only.) -/
theorem projective_finsupp {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] (ι : Type u) : Module.Projective R (ι →₀ M) :=
  letI : DecidableEq ι := Classical.decEq ι
  letI : (m : M) → Decidable (m ≠ 0) := fun m => Classical.dec _
  letI e := (finsuppLequivDFinsupp (M := M) (ι := ι) R)
  Module.Projective.of_split (M := Π₀ _ : ι, M) e.toLinearMap e.symm.toLinearMap (by ext x; simp)

/-- **Restriction of scalars along a surjective ring map preserves projectivity**, as soon as
`F S` itself is `R`-projective (Chase, Thm 2.1, preservation half).  In Chase's situation the
hypothesis holds because `F S ≅ Te` is a direct summand of `T`. -/
theorem projective_restrictScalars
    (hS : Projective ((restrictScalars π).obj (ModuleCat.of S S)))
    {X : ModuleCat.{u} S} (h : Projective X) :
    Projective ((restrictScalars π).obj X) := by
  have hX : Module.Projective S X := (IsProjective.iff_projective (R := S) _).mpr h
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hX
  let _ : Module R S := Module.compHom S π
  let _ : Module R (X : Type u) := Module.compHom (X : Type u) π
  have hbase : Module.Projective R S := (IsProjective.iff_projective (R := R) S).mpr hS
  have hfree : Module.Projective R ((X : Type u) →₀ S) := projective_finsupp _
  have hsplit : Module.Projective R (X : Type u) := by
    refine Module.Projective.of_split (M := (X : Type u) →₀ S)
      { toFun := s, map_add' := s.map_add, map_smul' := fun r x => s.map_smul (π r) x }
      { toFun := Finsupp.linearCombination S id
        map_add' := (Finsupp.linearCombination S id).map_add
        map_smul' := fun r f => (Finsupp.linearCombination S id).map_smul (π r) f } ?_
    exact LinearMap.ext fun x => LinearMap.congr_fun hs x
  exact (IsProjective.iff_projective (R := R) (X : Type u)).mp hsplit

/-- **Chase's Theorem 2.1 in every dimension**: `pd_R (F X) ≤ pd_S X`, given that `F S` is
`R`-projective.  (Combined with `projective_of_restrictScalars` and the reflection induction, this
is the equality `pd_R (F X) = pd_S X`; only this half is needed downstream.) -/
theorem hasProjectiveDimensionLT_restrictScalars_of_surjective
    (hS : Projective ((restrictScalars π).obj (ModuleCat.of S S))) :
    ∀ (n : ℕ) (X : ModuleCat.{u} S), HasProjectiveDimensionLT X n →
      HasProjectiveDimensionLT ((restrictScalars π).obj X) n
  | 0, X, h => by
      rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton] at h ⊢
      exact h
  | 1, X, h =>
      projective_iff_hasProjectiveDimensionLT_one.mp
        (projective_restrictScalars hS (projective_iff_hasProjectiveDimensionLT_one.mpr h))
  | (n + 2), X, h => by
      have hSE := freePres_shortExact X
      have hP1 : HasProjectiveDimensionLT (freePres X).X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
      have hP : HasProjectiveDimensionLT (freePres X).X₂ (n + 1) :=
        hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
      have hK : HasProjectiveDimensionLT (freePres X).X₁ (n + 1) :=
        hSE.hasProjectiveDimensionLT_X₁ (n + 1) hP h
      have hFK := hasProjectiveDimensionLT_restrictScalars_of_surjective hS (n + 1) _ hK
      have hFP1 : HasProjectiveDimensionLT
          ((freePres X).map (restrictScalars π)).X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp
          (projective_restrictScalars hS inferInstance)
      have hFP : HasProjectiveDimensionLT ((freePres X).map (restrictScalars π)).X₂ (n + 2) :=
        hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
      exact (shortExact_map_restrictScalars hSE).hasProjectiveDimensionLT_X₃ (n + 1) hFK hFP

end DartLean
