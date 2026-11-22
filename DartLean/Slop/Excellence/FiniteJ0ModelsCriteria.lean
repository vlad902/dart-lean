module

public import DartLean.Slop.Excellence.JTwoDimOne

@[expose] public section

namespace DartLean

/-! # Two sources of `HasFiniteJ0Models`

* `hasFiniteJ0Models_of_isJ2`: a J-2 domain.  The module-finite model `R'` of
  `exists_subalgebra_finite_isFractionRing` is of finite type, so its regular locus is open, and
  it contains the generic point.
* `hasFiniteJ0Models_of_isJ0_of_charZero`: a Noetherian J-0 domain of characteristic zero.  The
  same model `R'` is J-0 by Stacks 07PB (`isJ0_of_isJ0_of_isSeparable`), the fraction field
  extension being separable in characteristic zero. -/

namespace FiniteJ0Models

/-- The generic point of a domain is a regular point. -/
theorem bot_mem_regularLocus (B : Type u) [CommRing B] [IsDomain B] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈ regularLocus B := by
  change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal B))
  have : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
  infer_instance

/-- A J-2 domain has finite J-0 models. -/
theorem hasFiniteJ0Models_of_isJ2 (A : Type u) [CommRing A] [IsDomain A] (hJ : IsJ2 A) :
    HasFiniteJ0Models A := by
  intro K' _ _ _ _ hfin
  obtain ⟨R', hR'fin, hfrac⟩ := exists_subalgebra_finite_isFractionRing A K'
  refine ⟨R', hR'fin, hfrac, ?_⟩
  have hft : Algebra.FiniteType A R' := inferInstance
  have hopen : IsOpen (regularLocus R') := isClosed_compl_iff.mp (hJ R' hft)
  exact ⟨regularLocus R', hopen, ⟨_, bot_mem_regularLocus R'⟩, subset_rfl⟩

/-- A Noetherian J-0 domain of characteristic zero has finite J-0 models. -/
theorem hasFiniteJ0Models_of_isJ0_of_charZero (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CharZero A] (hA : IsJ0 A) : HasFiniteJ0Models A := by
  intro K' _ _ _ _ hfin
  obtain ⟨R', hR'fin, hfrac⟩ := exists_subalgebra_finite_isFractionRing A K'
  refine ⟨R', hR'fin, hfrac, ?_⟩
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : FiniteDimensional (FractionRing A) K' := hfin
  have : Algebra.IsSeparable (FractionRing A) K' := inferInstance
  have : Algebra.FiniteType A R' := inferInstance
  have hinjAK' : Function.Injective (algebraMap A K') := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K']
    exact (algebraMap (FractionRing A) K').injective.comp (IsFractionRing.injective A _)
  have hinj : Function.Injective (algebraMap A R') := by
    intro x y h
    apply hinjAK'
    have := congrArg Subtype.val h
    simpa using this
  exact isJ0_of_isJ0_of_isSeparable hinj (FractionRing A) K' hA

end FiniteJ0Models

end DartLean
