module

public import DartLean.Slop.CommutativeAlgebra.GenericSmoothness
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import MathlibPRs.PR29699.RingTheory.RegularLocalRing.GlobalDimension
public import MathlibPRs.PR46021.RingTheory.RegularLocalRing.AuslanderBuchsbaumSerre
public import TauCeti.RingTheory.KrullDimension.Integral

@[expose] public section

universe u

namespace DartLean

open CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

/-! # Descent of regularity along a module-finite free extension -/

section RestrictScalars

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

/-- The `R`-module structure produced by `ModuleCat.restrictScalars (algebraMap R T)` agrees with
any `R`-module structure making `M` a scalar tower over `R → T`. -/
def restrictScalarsLinearEquiv (M : Type u) [AddCommGroup M] [Module T M] [Module R M]
    [IsScalarTower R T M] :
    M ≃ₗ[R] ((ModuleCat.restrictScalars (algebraMap R T)).obj (ModuleCat.of T M)) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' r x := (algebraMap_smul T r x).symm
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

variable [Module.Free R T]

/-- Restriction of scalars along `R → T` with `T` free as an `R`-module sends projective
`T`-modules to projective `R`-modules; stated as a projective-dimension bound so that it feeds
directly into the induction below. -/
theorem hasProjectiveDimensionLT_restrictScalars_one (X : ModuleCat.{u} T) [Projective X] :
    HasProjectiveDimensionLT
      ((ModuleCat.restrictScalars (algebraMap R T)).obj X) 1 := by
  have hX : Module.Projective T X := ModuleCat.projective_of_module_projective X
  obtain ⟨s, hs⟩ := hX
  let Y : ModuleCat.{u} T := ModuleCat.of T (X →₀ T)
  let h : Retract X Y :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom (Finsupp.linearCombination T id)
      retract := by ext x; exact hs x }
  have hYproj : Projective ((ModuleCat.restrictScalars (algebraMap R T)).obj Y) := by
    have : Module.Free R (X →₀ T) := inferInstance
    have hfree : Module.Free R ((ModuleCat.restrictScalars (algebraMap R T)).obj Y) :=
      Module.Free.of_equiv (restrictScalarsLinearEquiv (R := R) (T := T) (X →₀ T))
    exact ModuleCat.projective_of_free (R := R)
      (M := (ModuleCat.restrictScalars (algebraMap R T)).obj Y)
      (Module.Free.chooseBasis R ((ModuleCat.restrictScalars (algebraMap R T)).obj Y))
  exact (h.map (ModuleCat.restrictScalars (algebraMap R T))).hasProjectiveDimensionLT 1

/-- **Restriction of scalars does not raise projective dimension** when `T` is free (more
generally, projective) over `R`: a `T`-module of projective dimension `< k` has projective
dimension `< k` over `R` as well. -/
theorem hasProjectiveDimensionLT_restrictScalars (k : ℕ) (X : ModuleCat.{u} T)
    [HasProjectiveDimensionLT X k] :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars (algebraMap R T)).obj X) k := by
  induction k generalizing X with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero] at *
    exact Functor.map_isZero _ ‹_›
  | succ n ih =>
    rcases n with _ | m
    · have : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr ‹_›
      exact hasProjectiveDimensionLT_restrictScalars_one X
    · have hX3 : HasProjectiveDimensionLT X (m + 2) := ‹_›
      set F := ModuleCat.restrictScalars.{u} (algebraMap R T) with hF
      let S := ShortComplex.mk _ _ (kernel.condition (Projective.π X))
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel S.g) }
      have h2 : HasProjectiveDimensionLT S.X₂ (m + 1) :=
        hasProjectiveDimensionLT_of_ge S.X₂ 1 (m + 1) (by lia)
      have h1 : HasProjectiveDimensionLT S.X₁ (m + 1) :=
        hS.hasProjectiveDimensionLT_X₁ (m + 1) h2 hX3
      have h1' : HasProjectiveDimensionLT (F.obj S.X₁) (m + 1) := ih S.X₁
      have : HasProjectiveDimensionLT (F.obj S.X₂) 1 :=
        hasProjectiveDimensionLT_restrictScalars_one (R := R) S.X₂
      have h2' : HasProjectiveDimensionLT (F.obj S.X₂) (m + 2) :=
        hasProjectiveDimensionLT_of_ge (F.obj S.X₂) 1 (m + 2) (by lia)
      exact (hS.map_of_exact F).hasProjectiveDimensionLT_X₃ (m + 1) h1' h2'

/-- Concrete-module form of `hasProjectiveDimensionLT_restrictScalars`. -/
theorem hasProjectiveDimensionLE_restrictScalars (N : Type u) [AddCommGroup N] [Module T N]
    [Module R N] [IsScalarTower R T N] (k : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of T N) k] :
    HasProjectiveDimensionLE (ModuleCat.of R N) k := by
  have := hasProjectiveDimensionLT_restrictScalars (R := R) (k + 1) (ModuleCat.of T N)
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := (ModuleCat.restrictScalars (algebraMap R T)).obj (ModuleCat.of T N))
    (N := ModuleCat.of R N) (restrictScalarsLinearEquiv (R := R) (T := T) N).symm k

end RestrictScalars

section Descent

/-- **Descent of regularity along a module-finite free extension.**  If `R` is a Noetherian local
ring, `T` is a nontrivial regular ring which is finite and free as an `R`-module, then `R` is a
regular local ring.

The proof is Serre's criterion: `gl.dim T = dim T ≤ dim R =: d`, restriction of scalars along
`R → T` does not raise projective dimension (`hasProjectiveDimensionLT_restrictScalars`, using
that `T` is `R`-free), and every `R`-module `M` is a retract of `T ⊗[R] M`. -/
theorem IsRegularLocalRing.of_module_finite_free (R T : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing T] [Nontrivial T] [Algebra R T] [Module.Finite R T]
    [Module.Free R T] [IsRegularRing T] : IsRegularLocalRing R := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = (d : ℕ) := by
    have hht : (maximalIdeal R).height ≠ ⊤ :=
      (((maximalIdeal R).finiteHeight_iff).mp inferInstance).resolve_left Ideal.IsPrime.ne_top'
    obtain ⟨d, hdh⟩ := ENat.ne_top_iff_exists.mp hht
    refine ⟨d, ?_⟩
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hdh]
    rfl
  have hgd : globalDimension.{u} T ≤ (d : ℕ) := by
    rw [IsRegularRing.globalDimension_eq_ringKrullDim T, ← hd]
    have : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
    exact TauCeti.ringKrullDim_le_of_isIntegral
  have hall : ∀ N : ModuleCat.{u} T, HasProjectiveDimensionLE N d :=
    (globalDimension_le_iff T d).mp hgd
  -- the maximal ideal of `R`, tensored up to `T`
  have : HasProjectiveDimensionLE
      (ModuleCat.of T (T ⊗[R] ↥(maximalIdeal R))) d := hall _
  have hR : HasProjectiveDimensionLE
      (ModuleCat.of R (T ⊗[R] ↥(maximalIdeal R))) d :=
    hasProjectiveDimensionLE_restrictScalars (R := R) (T := T) _ d
  -- `T ⊗[R] 𝔪 ≅ ι →₀ 𝔪` as `R`-modules, and `𝔪` is a retract of that
  let ι := Module.Free.ChooseBasisIndex R T
  let b : Module.Basis ι R T := Module.Free.chooseBasis R T
  have : Nonempty ι := b.index_nonempty
  let e : (T ⊗[R] ↥(maximalIdeal R)) ≃ₗ[R] (ι →₀ ↥(maximalIdeal R)) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl R _)) ≪≫ₗ
      TensorProduct.finsuppScalarLeft R (maximalIdeal R) ι
  have : HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ ↥(maximalIdeal R))) d :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of R (T ⊗[R] ↥(maximalIdeal R)))
      (N := ModuleCat.of R (ι →₀ ↥(maximalIdeal R))) e d
  let i₀ : ι := Classical.arbitrary ι
  let retr : Retract (ModuleCat.of R ↥(maximalIdeal R))
      (ModuleCat.of R (ι →₀ ↥(maximalIdeal R))) :=
    { i := ModuleCat.ofHom (Finsupp.lsingle i₀)
      r := ModuleCat.ofHom (FunLike.evalLinearMap R (ι →₀ ↥(maximalIdeal R)) i₀)
      retract := by ext x; simp }
  have : HasProjectiveDimensionLE (ModuleCat.of R ↥(maximalIdeal R)) d :=
    retr.hasProjectiveDimensionLT (d + 1)
  refine IsRegularLocalRing.of_maximalIdeal_hasProjectiveDimensionLE ⟨d, ?_⟩
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R ↥(maximalIdeal R))
    (N := ModuleCat.of R (Shrink.{u} (maximalIdeal R)))
    (Shrink.linearEquiv R (maximalIdeal R)).symm d

end Descent

section Integral

variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- An element `g ≠ 0` of a domain `S`, integral over a subring `R`, satisfies an integral
equation over `R` whose constant term is nonzero: divide out the largest power of `X`. -/
theorem exists_aeval_eq_zero_coeff_zero_ne_zero [IsDomain R] {g : S} (hg : g ≠ 0)
    {p : Polynomial R} (hp0 : p ≠ 0) (hp : Polynomial.aeval g p = 0) :
    ∃ q : Polynomial R, q ≠ 0 ∧ Polynomial.aeval g q = 0 ∧ q.coeff 0 ≠ 0 := by
  classical
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h0 : p.coeff 0 = 0
    · have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨p', rfl⟩ := hdvd
      have hp'0 : p' ≠ 0 := fun h => hp0 (by simp [h])
      have hlt : p'.natDegree < n := by
        subst hn
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp'0, Polynomial.natDegree_X]
        lia
      refine ih _ hlt hp'0 ?_ rfl
      have : g * Polynomial.aeval g p' = 0 := by simpa using hp
      exact (mul_eq_zero.mp this).resolve_left hg
    · exact ⟨p, hp0, hp, h0⟩

/-- **Step 1 of Stacks [07PA]**: if `g ≠ 0` in a domain `S` module-finite over a domain `R`, then
some `f ≠ 0` in `R` has `algebraMap R S f ∈ (g)`.  Consequently every prime of `S` whose
contraction avoids `f` avoids `g`. -/
theorem exists_ne_zero_algebraMap_mem_span [IsDomain R] [Module.Finite R S]
    {g : S} (hg : g ≠ 0) :
    ∃ f : R, f ≠ 0 ∧ algebraMap R S f ∈ Ideal.span ({g} : Set S) := by
  classical
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) g
  have hp' : Polynomial.aeval g p = 0 := by rw [Polynomial.aeval_def]; exact hp
  obtain ⟨q, hq0, hq, hqc⟩ :=
    exists_aeval_eq_zero_coeff_zero_ne_zero hg hpm.ne_zero hp'
  refine ⟨q.coeff 0, hqc, ?_⟩
  have hsplit : Polynomial.X * q.divX + Polynomial.C (q.coeff 0) = q := Polynomial.X_mul_divX_add q
  have hval : g * Polynomial.aeval g q.divX + algebraMap R S (q.coeff 0) = 0 := by
    have hcalc : Polynomial.aeval g (Polynomial.X * q.divX + Polynomial.C (q.coeff 0)) = 0 := by
      rw [hsplit]; exact hq
    simpa only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using hcalc
  have h2 : algebraMap R S (q.coeff 0) = -(g * Polynomial.aeval g q.divX) := by
    linear_combination hval
  rw [h2]
  exact Ideal.mem_span_singleton'.mpr ⟨-(Polynomial.aeval g q.divX), by ring⟩

end Integral

section Localization

/-- If every prime of `S` disjoint from `N` is a regular point, then the localization `N⁻¹S`
is a regular ring. -/
theorem isRegularRing_of_isLocalization_of_forall_isRegularLocalRing {S T : Type u}
    [CommRing S] [IsNoetherianRing S]
    [CommRing T] [Algebra S T] (N : Submonoid S) [IsLocalization N T]
    (h : ∀ q : Ideal S, ∀ _ : q.IsPrime, Disjoint (N : Set S) (q : Set S) →
      IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularRing T := by
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing N T inferInstance
  rw [isRegularRing_iff]
  intro P hP
  set q : Ideal S := P.comap (algebraMap S T) with hq
  have hqp : q.IsPrime := Ideal.comap_isPrime _ _
  have hdisj : Disjoint (N : Set S) (q : Set S) := by
    rw [Set.disjoint_left]
    intro a ha haq
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ haq
      (IsLocalization.map_units T ⟨a, ha⟩))
  have := h q hqp hdisj
  -- transport along `S_q ≃ T_P`
  have hloc : IsLocalization q.primeCompl (Localization.AtPrime P) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization N _ P
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (Localization.AtPrime P)).toRingEquiv

end Localization

section JZero

open PrimeSpectrum

/-- **Stacks [07PA]** (More on Algebra, Lemma 15.48.4), module-finite form: if `R ⊆ S` is a
module-finite extension of Noetherian domains and `S` is J-0, then `R` is J-0.

No extra hypothesis (such as finiteness of `dim S`) is needed: in the module-finite case the
generic flatness input of Stacks' proof is replaced by openness of the free locus
(`Module.isOpen_freeLocus`) and Algebra 10.164.4 by the Serre-criterion descent
`IsRegularLocalRing.of_module_finite_free`. -/
@[stacks 07PA "module-finite case"]
theorem isJ0_of_module_finite_of_isJ0 {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) (hS : IsJ0 S) : IsJ0 R := by
  classical
  have : IsNoetherianRing S := isNoetherianRing_iff.mpr (isNoetherian_of_tower R inferInstance)
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  -- Step 1: move the localization from `S` down to `R`
  obtain ⟨g, hg0, hgreg⟩ := isJ0_iff_exists_ne_zero.mp hS
  obtain ⟨f, hf0, hfg⟩ := exists_ne_zero_algebraMap_mem_span (R := R) (S := S) hg0
  -- Step 2: `D(f')` inside the free locus of `S` as an `R`-module
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Module.freeLocus R S := by
    have : IsLocalization (nonZeroDivisors R) (Localization.AtPrime (⊥ : Ideal R)) := by
      rw [← Ideal.primeCompl_bot]; infer_instance
    have : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := ‹_›
    let : Field (Localization.AtPrime (⊥ : Ideal R)) := IsFractionRing.toField R
    exact Module.Free.of_divisionRing _ _
  obtain ⟨-, ⟨f', rfl⟩, hmem, hsub⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hgen Module.isOpen_freeLocus
  have hf'0 : f' ≠ 0 := by
    rintro rfl
    exact (mem_basicOpen _ _).mp hmem (Ideal.zero_mem _)
  -- Step 4: `D(f * f') ⊆ regularLocus R`
  refine isJ0_iff_exists_ne_zero.mpr ⟨f * f', mul_ne_zero hf0 hf'0, ?_⟩
  refine isRegularRing_away_of_basicOpen_subset_regularLocus _ ?_
  intro P hP
  rw [SetLike.mem_coe, mem_basicOpen] at hP
  have : P.asIdeal.IsPrime := P.isPrime
  have hfP : f ∉ P.asIdeal := fun h => hP (Ideal.mul_mem_right _ _ h)
  have hf'P : f' ∉ P.asIdeal := fun h => hP (Ideal.mul_mem_left _ _ h)
  set p : Ideal R := P.asIdeal with hp
  set Rp := Localization.AtPrime p with hRp
  set T := Rp ⊗[R] S with hT
  -- `T` is a localization of `S`
  let : Algebra S T := Algebra.TensorProduct.rightAlgebra (R := R) (A := Rp) (B := S)
  have hTloc : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) T :=
    IsLocalization.tensorRight (S := S) (A := Rp) p.primeCompl
  have hNle : Algebra.algebraMapSubmonoid S p.primeCompl ≤ nonZeroDivisors S := by
    rintro x ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero (fun h => ha ?_)
    have ha0 : a = 0 := hinj (by simpa using h)
    simp [ha0]
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hNle
  have hTreg : IsRegularRing T := by
    refine isRegularRing_of_isLocalization_of_forall_isRegularLocalRing
      (Algebra.algebraMapSubmonoid S p.primeCompl) ?_
    intro q hq hdisj
    have := hq
    have hgq : g ∉ q := by
      intro hgq
      have : algebraMap R S f ∈ q := (Ideal.span_le.mpr (by simpa using hgq)) hfg
      have hfq : f ∈ q.comap (algebraMap R S) := this
      have : f ∈ p := by
        by_contra hfp
        exact (Set.disjoint_left.mp hdisj ⟨f, hfp, rfl⟩) hfq
      exact hfP this
    exact isRegularLocalRing_atPrime_of_isRegularRing_away S hgreg q hgq
  -- `T` is finite free over `Rp`
  have : Module.Finite Rp T := inferInstance
  have : Module.Free Rp T := (Module.mem_freeLocus_iff_tensor P Rp).mp (hsub hf'P)
  exact IsRegularLocalRing.of_module_finite_free Rp T

end JZero

end DartLean
