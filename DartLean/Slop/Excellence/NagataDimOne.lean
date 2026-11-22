module

public import DartLean.Slop.Excellence.DedekindExcellent
public import DartLean.Slop.Excellence.JTwoDimOne
public import DartLean.Slop.RingProperties.P_139.Meta

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct
open IsLocalRing

/-! # A one-dimensional Noetherian N-2 domain is a G-ring, hence universally Japanese

Let `A` be a Noetherian N-2 domain of Krull dimension `≤ 1`.  This file proves

* `isGrothendieckRing_of_isJapanese_of_dimensionLEOne`: `A` is a **G-ring**;
* `isJ2_of_krullDimLE_one_of_isDomain_of_isJapanese`: `A` is **J-2** (Matsumura, *Commutative
  Algebra*, 2nd ed. (1980), (32.B) Remark 32.1);
* `P139.isJapanese_of_finiteType_of_isJapanese_of_dimensionLEOne`: `A` is **universally
  Japanese**, i.e. every finite-type `A`-algebra which is a domain is N-2.

So `A` is quasi-excellent, and a Nagata ring in DaRT's sense (`PROP_000140`).  The last statement
is the dimension-one case of **Nagata's theorem** (Matsumura, *Commutative Algebra*, 2nd ed.
(1980), (31.H) Theorem 72; Stacks [0334](https://stacks.math.columbia.edu/tag/0334)): a
one-dimensional Noetherian N-2 domain is a Nagata ring in Matsumura's sense ((31.A): every
`A ⧸ 𝔭` is `A` itself or a field).

## Route: no Nagata's theorem needed

The general proof of Nagata's theorem (Stacks 032O + 0334, or Matsumura's (31.H), which uses
Theorems 70 and 71 on analytic unramification) is **avoided**.  Instead:

1. **G-ring.**  For a prime `𝔭` put `D = A_𝔭` (a Noetherian local N-2 domain of dimension `≤ 1`)
   and `K = Frac D`.  The formal fibres of `D` over the closed point are trivial, so (as in
   `DartLean.hasGeometricallyRegularFormalFibers_atPrime_of_charZero`, Stacks 07PN) it suffices
   to show that `L ⊗_D D^∧` is regular for every finite `L / K`.  Let `B` be the integral
   closure of `D` in `L`.  By N-2, `B` is finite over `D`; it is a Noetherian normal domain of
   dimension `≤ 1`, i.e. a **Dedekind domain**.  Now
   `L ⊗_D D^∧ = L ⊗_B (B ⊗_D D^∧) = ∏_𝔫 L ⊗_B (B_𝔫)^∧ = ∏_𝔫 L ⊗_{B_𝔫} (B_𝔫)^∧`
   (Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9), `DartLean.tensorEquivPi'`), and
   each factor is a localization of the completion of the DVR `B_𝔫`, which is regular
   (Stacks [07NY](https://stacks.math.columbia.edu/tag/07NY)).  Inseparable `L` cause no
   trouble: this is exactly where N-2 (rather than N-1) is used.
2. **J-2** is `isJ2_of_forall_hasFiniteJ0Models` (Stacks 07PC), as in `DartLean/Slop/Excellence/JTwoDimOne.lean`.
3. **Universally Japanese** then follows from quasi-excellence
   (`P139.isJapanese_of_isGrothendieckRing_of_finiteType`, Stacks
   [07QV](https://stacks.math.columbia.edu/tag/07QV), with J-2 ascending along finite type maps).
-/

/-! ## Regularity toolkit -/

/-- **A finite product of regular rings is regular.** -/
theorem isRegularRing_pi {ι : Type u} [Finite ι] (C : ι → Type u) [∀ i, CommRing (C i)]
    [∀ i, IsRegularRing (C i)] : IsRegularRing (∀ i, C i) := by
  have : ∀ i, IsNoetherianRing (C i) := fun _ ↦ inferInstance
  have : IsNoetherianRing (∀ i, C i) := inferInstance
  rw [isRegularRing_iff]
  intro P hP
  exact PiSpec.forall_localizationAtPrime (Q := IsRegularLocalRing) C
    (fun e h ↦ IsRegularLocalRing.of_ringEquiv e)
    (fun j p _ ↦ IsRegularRing.isRegularLocalRing_localization p) P

/-- **The generic formal fibre of a regular local ring is regular**: `F ⊗_E E^∧` is a
localization of the regular ring `E^∧`
(Stacks [07NY](https://stacks.math.columbia.edu/tag/07NY)). -/
theorem isRegularRing_fractionRing_tensor_localCompletion (E : Type u) [CommRing E]
    [IsRegularLocalRing E] (F : Type u) [Field F] [Algebra E F] [IsFractionRing E F] :
    IsRegularRing (F ⊗[E] localCompletion E) := by
  have : IsRegularLocalRing (localCompletion E) := isRegularLocalRing_localCompletion E
  have : IsRegularRing (localCompletion E) := isRegularRing_of_isRegularLocalRing _
  have : IsRegularRing (localCompletion E ⊗[E] F) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (localCompletion E) (nonZeroDivisors E))
      (localCompletion E ⊗[E] F)
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm E (localCompletion E) F).toRingEquiv

/-! ## The generic formal fibre -/

/-- `L ⊗_D D^∧` is regular when `L` is the fraction field of a Dedekind domain `B` finite over
the Noetherian local ring `D`; stated over an abstract `B` to keep instance search cheap. -/
private theorem isRegularRing_tensor_localCompletion_of_isDedekindDomain (D : Type u) [CommRing D]
    [IsLocalRing D] [IsNoetherianRing D] (B : Type u) [CommRing B] [IsDedekindDomain B]
    [Algebra D B] [Module.Finite D B] (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra D L] [IsScalarTower D B L] :
    IsRegularRing (L ⊗[D] localCompletion D) := by
  classical
  have : Finite (MaximalSpectrum B) := finite_maximalSpectrum D B
  have : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  -- each factor `L ⊗_B (B_𝔫)^∧` is regular
  have hfac : ∀ i : MaximalSpectrum B,
      IsRegularRing (L ⊗[B] localCompletion (Localization.AtPrime i.asIdeal)) := by
    intro i
    have hle : i.asIdeal.primeCompl ≤ nonZeroDivisors B := i.asIdeal.primeCompl_le_nonZeroDivisors
    have hg : ∀ y : i.asIdeal.primeCompl, IsUnit (algebraMap B L (y : B)) := fun y ↦
      IsLocalization.map_units L (⟨(y : B), hle y.property⟩ : nonZeroDivisors B)
    let : Algebra (Localization.AtPrime i.asIdeal) L :=
      (IsLocalization.lift (M := i.asIdeal.primeCompl) (S := Localization.AtPrime i.asIdeal)
        hg).toAlgebra
    have : IsScalarTower B (Localization.AtPrime i.asIdeal) L :=
      IsScalarTower.of_algebraMap_eq fun r ↦
        (IsLocalization.lift_eq (M := i.asIdeal.primeCompl)
          (S := Localization.AtPrime i.asIdeal) hg r).symm
    have : IsFractionRing (Localization.AtPrime i.asIdeal) L :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization i.asIdeal.primeCompl _ L
    have h := isRegularRing_fractionRing_tensor_localCompletion
      (Localization.AtPrime i.asIdeal) L
    exact IsRegularRing.of_ringEquiv
      (tensorLocalizationEquiv B i.asIdeal.primeCompl (Localization.AtPrime i.asIdeal)
        (localCompletion (Localization.AtPrime i.asIdeal)) L).toRingEquiv
  have hprod : IsRegularRing
      (∀ i : MaximalSpectrum B, L ⊗[B] localCompletion (Localization.AtPrime i.asIdeal)) :=
    isRegularRing_pi _
  -- `L ⊗_D D^∧ ≃ ∏ᵢ L ⊗_B (B_𝔫ᵢ)^∧`
  refine IsRegularRing.of_ringEquiv (R := ∀ i : MaximalSpectrum B,
    L ⊗[B] localCompletion (Localization.AtPrime i.asIdeal)) ?_
  refine RingEquiv.symm ?_
  refine RingEquiv.trans ?_
    (Algebra.TensorProduct.piRight B B L
      (fun i : MaximalSpectrum B ↦ localCompletion (Localization.AtPrime i.asIdeal))).toRingEquiv
  refine RingEquiv.trans ?_
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := L))
      (tensorEquivPi' D B)).toRingEquiv
  exact (Algebra.TensorProduct.cancelBaseChange D B B L (localCompletion D)).toRingEquiv.symm

/-- **The generic formal fibre of a one-dimensional local domain with finite normalizations is
geometrically regular.**  Let `D` be a Noetherian local domain of dimension `≤ 1` with fraction
field `K`, such that the integral closure of `D` in every finite extension `L / K` is finite over
`D` (i.e. `D` is N-2).  Then `L ⊗_D D^∧` is regular for every such `L`.  See the file header. -/
theorem isGeomRegularFibre_of_finite_integralClosure (D : Type u) [CommRing D] [IsLocalRing D]
    [IsDomain D] [IsNoetherianRing D] [Ring.DimensionLEOne D]
    (K : Type u) [Field K] [Algebra D K] [IsFractionRing D K]
    (hfin : ∀ (L : Type u) [Field L] [Algebra D L] [Algebra K L] [IsScalarTower D K L],
      Module.Finite K L → Module.Finite D (integralClosure D L)) :
    IsGeomRegularFibre D K := by
  classical
  intro L _ _ _ _ hKL
  have : FiniteDimensional K L := hKL
  have : Module.Finite D (integralClosure D L) := hfin L hKL
  have : IsFractionRing (integralClosure D L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have : IsIntegrallyClosed (integralClosure D L) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : IsNoetherianRing (integralClosure D L) := IsNoetherianRing.of_finite D _
  have : IsDedekindDomain (integralClosure D L) := { }
  exact isRegularRing_tensor_localCompletion_of_isDedekindDomain D (integralClosure D L) L

/-- **N-2 against an arbitrary fraction field.**  `P138.IsJapanese D` is phrased with
`FractionRing D`; this restates it for any fraction field `K` of `D`. -/
theorem P138.IsJapanese.finite_integralClosure {D : Type u} [CommRing D] [IsDomain D]
    (hJ : P138.IsJapanese D) (K : Type u) [Field K] [Algebra D K] [IsFractionRing D K]
    (L : Type u) [Field L] [Algebra D L] [Algebra K L] [IsScalarTower D K L]
    (hKL : Module.Finite K L) : Module.Finite D (integralClosure D L) := by
  let e : FractionRing D ≃ₐ[D] K := IsLocalization.algEquiv (nonZeroDivisors D) _ _
  let : Algebra (FractionRing D) L :=
    ((algebraMap K L).comp (e : FractionRing D →+* K)).toAlgebra
  have : IsScalarTower D (FractionRing D) L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap D L r = algebraMap K L (e (algebraMap D (FractionRing D) r))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  refine hJ L ?_
  refine Module.Finite.of_equiv_equiv (e : FractionRing D ≃+* K).symm (RingEquiv.refl L) ?_
  ext x
  change algebraMap K L (e (e.symm x)) = algebraMap K L x
  rw [AlgEquiv.apply_symm_apply]

/-- **The generic formal fibre of `A_𝔭` is geometrically regular**, for `A` a Noetherian N-2
domain of dimension `≤ 1` and `𝔭` any prime. -/
theorem genericFibreGeomRegular_of_isJapanese_of_dimensionLEOne (A : Type u) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A] (hJ : P138.IsJapanese A)
    (𝔭 : Ideal A) [𝔭.IsPrime] : GenericFibreGeomRegular A 𝔭 := by
  intro D _ _ _ _ K _ _ _
  have hle := 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors (M := 𝔭.primeCompl) D hle
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing 𝔭.primeCompl D inferInstance
  have : Ring.DimensionLEOne D := Ring.DimensionLEOne.localization D hle
  have hJD : P138.IsJapanese D := hJ.of_isLocalization 𝔭.primeCompl hle
  exact isGeomRegularFibre_of_finite_integralClosure D K
    fun L _ _ _ _ hKL ↦ hJD.finite_integralClosure K L hKL

/-! ## The G-ring property -/

section GRing

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [Ring.DimensionLEOne A]

/-- **The formal fibres of `A_𝔭` are geometrically regular**, for `A` a Noetherian N-2 domain of
dimension `≤ 1`.  The proof is `hasGeometricallyRegularFormalFibers_atPrime_of_charZero`
(`DartLean/Slop/Excellence/DedekindExcellent.lean`) with the characteristic-zero regular input replaced by
`genericFibreGeomRegular_of_isJapanese_of_dimensionLEOne`. -/
theorem hasGeometricallyRegularFormalFibers_atPrime_of_isJapanese (hJ : P138.IsJapanese A)
    (p : Ideal A) [p.IsPrime] :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime p) := by
  classical
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  refine hasGeometricallyRegularFormalFibers_of_fibres fun q hq ↦ ?_
  have := hq
  have : Nontrivial (Localization.AtPrime p ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (Localization.AtPrime p ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  refine IsGeomRegularFibre.of_quotient q q.ResidueField ?_
  let := LocQuot.algebra (A := A) q
  have := LocQuot.isLocalization p q
  have hcon : (LocQuot.con (A := A) q).IsPrime := inferInstance
  rcases eq_or_ne (LocQuot.con (A := A) q) ⊥ with h0 | h0
  · -- `q` lies over `(0)`: `A ⧸ (q ∩ A) ≅ A`
    have e : A ≃+* (A ⧸ LocQuot.con (A := A) q) :=
      (quotientBotRingEquiv A).trans (Ideal.quotEquivOfEq h0.symm)
    have : IsDomain (A ⧸ LocQuot.con (A := A) q) := Ideal.Quotient.isDomain _
    have : IsNoetherianRing (A ⧸ LocQuot.con (A := A) q) := inferInstance
    have : Ring.DimensionLEOne (A ⧸ LocQuot.con (A := A) q) :=
      Ring.DimensionLEOne.of_ringEquiv e.symm
    exact genericFibreGeomRegular_of_isJapanese_of_dimensionLEOne _ (hJ.of_ringEquiv' e)
      (LocQuot.img p q) _ q.ResidueField
  · -- `q` lies over a maximal ideal: `A ⧸ (q ∩ A)` is a field, hence complete local
    have : (LocQuot.con (A := A) q).IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hcon
    let : Field (A ⧸ LocQuot.con (A := A) q) := Ideal.Quotient.field _
    have : IsAdicComplete (maximalIdeal (A ⧸ LocQuot.con (A := A) q))
        (A ⧸ LocQuot.con (A := A) q) :=
      isAdicComplete_maximalIdeal_of_field _
    exact genericFibreGeomRegular_of_isAdicComplete _ (LocQuot.img p q) _ q.ResidueField

/-- **A Noetherian N-2 domain of Krull dimension `≤ 1` is a G-ring.** -/
theorem isGrothendieckRing_of_isJapanese_of_dimensionLEOne (hJ : P138.IsJapanese A) :
    IsGrothendieckRing A :=
  ⟨inferInstance, fun p _ ↦ hasGeometricallyRegularFormalFibers_atPrime_of_isJapanese A hJ p⟩

end GRing

/-! ## J-2 -/

/-- A Noetherian **N-2 domain** of Krull dimension `≤ 1` is J-2 (Matsumura, *Commutative
Algebra*, 2nd ed. (1980), (32.B) Remark 32.1, argument applied to an N-2 domain).

Route: Stacks 07PC condition (4) in the form `HasFiniteJ0Models`
(`isJ2_of_forall_hasFiniteJ0Models`, `DartLean/Slop/Excellence/JTwoDimOne.lean`): for `𝔭 = ⊥` transport N-2
along `R ⧸ ⊥ ≃+* R` and use `hasFiniteJ0Models_of_isJapanese` (the integral closure is a Dedekind
domain); for `𝔭 ≠ ⊥`, `R ⧸ 𝔭` is a field, which has finite spectrum
(`hasFiniteJ0Models_of_finite_primeSpectrum`). -/
theorem isJ2_of_krullDimLE_one_of_isDomain_of_isJapanese (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (hJ : P138.IsJapanese R) : IsJ2 R := by
  have : Ring.DimensionLEOne R := dimensionLEOne_of_krullDimLE_one R
  refine isJ2_of_forall_hasFiniteJ0Models fun p _ ↦ ?_
  by_cases hp : p = ⊥
  · subst hp
    have : Ring.KrullDimLE 1 (R ⧸ (⊥ : Ideal R)) := Ring.krullDimLE_iff.mpr
      ((ringKrullDim_quotient_le ⊥).trans (Ring.krullDimLE_iff.mp ‹_›))
    have := dimensionLEOne_of_krullDimLE_one (R ⧸ (⊥ : Ideal R))
    exact hasFiniteJ0Models_of_isJapanese _ (hJ.of_ringEquiv' (RingEquiv.quotientBot R).symm)
  · have : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp ‹_›
    have : Finite (PrimeSpectrum (R ⧸ p)) := by
      let := Ideal.Quotient.field p
      infer_instance
    exact hasFiniteJ0Models_of_finite_primeSpectrum _

/-! ## Universally Japanese -/

/-- **A Noetherian N-2 domain of Krull dimension `≤ 1` is universally Japanese**: every
finite-type `R`-algebra which is a domain is N-2.  This is the dimension-one case of Nagata's
theorem (Matsumura, *Commutative Algebra*, 2nd ed. (1980), (31.H) Theorem 72; Stacks
[0334](https://stacks.math.columbia.edu/tag/0334)), proved here through quasi-excellence
(G-ring + J-2, then Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV)). -/
theorem P139.isJapanese_of_finiteType_of_isJapanese_of_krullDimLE_one {R A : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (hJ : P138.IsJapanese R)
    [CommRing A] [Algebra R A] [IsDomain A] (hft : Algebra.FiniteType R A) :
    P138.IsJapanese A := by
  have : Ring.DimensionLEOne R := dimensionLEOne_of_krullDimLE_one R
  exact P139.isJapanese_of_isGrothendieckRing_of_finiteType
    (isGrothendieckRing_of_isJapanese_of_dimensionLEOne R hJ) hft
    ((isJ2_of_krullDimLE_one_of_isDomain_of_isJapanese R hJ).of_finiteType hft)

end DartLean
