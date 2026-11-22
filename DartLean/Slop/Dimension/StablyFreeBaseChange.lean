module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

@[expose] public section

/-!
# Base change of a finite module of finite projective dimension over a local ring

Let `R` be a Noetherian **local** ring and `S` a flat `R`-algebra.  If `M` is a finite `R`-module of
finite projective dimension whose base change `S ⊗[R] M` happens to be *projective* over `S`, then
`S ⊗[R] M` is in fact **stably free**.

This is the homological ingredient of the Auslander–Buchsbaum theorem (Matsumura, *Commutative Ring
Theory*, Thm. 20.3): over a local ring finite projective modules are free, so a finite module of
finite projective dimension admits a *finite free* resolution; flatness carries that resolution to
`S`, where projectivity of `S ⊗[R] M` splits it off one step at a time.

Note that finite projective dimension alone does **not** make finite projective modules stably free
(a non-principal ideal of a Dedekind domain is a counterexample); locality of the base `R` is what
makes the resolution free rather than merely projective.
-/

universe u

open CategoryTheory TensorProduct

namespace DartLean

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {S : Type u} [CommRing S] [Algebra R S] [Module.Flat R S]

/-- If `M` is a finite `R`-module with `HasProjectiveDimensionLE _ n` over a Noetherian local ring
`R`, and its base change to a flat `R`-algebra `S` is projective, then that base change is stably
free. -/
theorem isStablyFree_baseChange (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M], HasProjectiveDimensionLE (ModuleCat.of R M) n →
      Module.Projective S (S ⊗[R] M) → Module.IsStablyFree S (S ⊗[R] M) := by
  induction n with
  | zero =>
    intro M _ _ _ hpd _
    have hcatproj : CategoryTheory.Projective (ModuleCat.of R M) := by
      rwa [CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero]
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr hcatproj
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    infer_instance
  | succ n ih =>
    intro M _ _ _ hpd hproj
    obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R M
    have hSE := LinearMap.shortExact_shortComplexKer hπ
    have hcatprojF : CategoryTheory.Projective (ModuleCat.of R (Fin r → R)) :=
      (IsProjective.iff_projective _).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker π)) n :=
      hSE.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance hpd
    have hKfin : Module.Finite R (LinearMap.ker π) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    -- base change of the presentation
    set ι : (LinearMap.ker π) →ₗ[R] (Fin r → R) := (LinearMap.ker π).subtype with hιdef
    have hex : Function.Exact (LinearMap.baseChange S ι) (LinearMap.baseChange S π) := by
      simpa only [LinearMap.baseChange_eq_lTensor] using
        lTensor_exact S (LinearMap.exact_subtype_ker_map π) hπ
    have hinj : Function.Injective (LinearMap.baseChange S ι) := by
      simpa only [LinearMap.baseChange_eq_lTensor] using
        Module.Flat.lTensor_preserves_injective_linearMap (M := S) ι
          (LinearMap.ker π).injective_subtype
    have hsurj : Function.Surjective (LinearMap.baseChange S π) := by
      simpa only [LinearMap.baseChange_eq_lTensor] using
        LinearMap.lTensor_surjective S hπ
    -- split the base-changed presentation using projectivity of `S ⊗ M`
    obtain ⟨sec, hsec⟩ :=
      Module.projective_lifting_property (LinearMap.baseChange S π) LinearMap.id hsurj
    obtain ⟨e, -⟩ := (hex.splitSurjectiveEquiv hinj) ⟨sec, hsec⟩
    -- `S ⊗ K` is a direct summand of a free module, hence projective
    have hfree : Module.Free S ((S ⊗[R] (LinearMap.ker π)) × (S ⊗[R] M)) :=
      Module.Free.of_equiv e
    have : Module.Projective S ((S ⊗[R] (LinearMap.ker π)) × (S ⊗[R] M)) := inferInstance
    have hprojK : Module.Projective S (S ⊗[R] (LinearMap.ker π)) :=
      Module.Projective.of_split (LinearMap.inl S (S ⊗[R] (LinearMap.ker π)) (S ⊗[R] M))
        (LinearMap.fst S (S ⊗[R] (LinearMap.ker π)) (S ⊗[R] M)) (LinearMap.ext fun _ ↦ rfl)
    have hsfK : Module.IsStablyFree S (S ⊗[R] (LinearMap.ker π)) := ih _ hK hprojK
    obtain ⟨N, _, _, _, _, _⟩ :=
      Module.IsStablyFree.exist_free_prod S (S ⊗[R] (LinearMap.ker π))
    have hfinK : Module.Finite S (S ⊗[R] (LinearMap.ker π)) := inferInstance
    let E : ((S ⊗[R] M) × ((S ⊗[R] (LinearMap.ker π)) × N)) ≃ₗ[S]
        ((S ⊗[R] (LinearMap.ker π)) × (S ⊗[R] M)) × N :=
      (LinearEquiv.prodAssoc S _ _ _).symm ≪≫ₗ
        (LinearEquiv.prodCongr (LinearEquiv.prodComm S _ _) (LinearEquiv.refl S N))
    have : Module.Free S (((S ⊗[R] (LinearMap.ker π)) × (S ⊗[R] M)) × N) := inferInstance
    have : Module.Free S ((S ⊗[R] M) × ((S ⊗[R] (LinearMap.ker π)) × N)) :=
      Module.Free.of_equiv E.symm
    exact Module.IsStablyFree.of_free_prod S (S ⊗[R] M) ((S ⊗[R] (LinearMap.ker π)) × N)

end DartLean
