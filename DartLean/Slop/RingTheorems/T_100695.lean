module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.RingProperties.P_90.Meta
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.CommutativeAlgebra.VamosUniform
public import DartLean.Slop.Products.PiFactor
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.Annihilators.AnnihilatorDomain

@[expose] public section

universe u

namespace DartLean

/-! # `T_100695` — commutative ∧ FGC ∧ semi-Noetherian ⟹ Goldie, coherent, ACC and DCC on annihilators

**Proof.**  Let `R` be commutative, FGC and semi-Noetherian.

1. *Decomposition.*  `R ≅ ∏ᵢ Rᵢ` (finite) with each `Rᵢ = R ⧸ (1 - eᵢ)` an FGC ring with a
   unique minimal prime `Pᵢ` (`IsFGCRing.exists_idempotent_decomposition`: Brandal–Wiegand's
   finiteness of minimal primes plus idempotent lifting; this is the decomposition step of
   Brandal, LNM 723, Main Theorem 9.1).
2. *Each factor is semi-Noetherian*: a factor of a product is a corner ring
   (`PiFactor.left_factor_of_MP_7`) and semi-Noetherianity passes to corners (`MP_7_P_176`).
3. *Each factor is Noetherian or a Bézout domain.*
   * `Rᵢ` local: it is an almost maximal valuation ring (Gill), so its ideals form a chain, and a
     semi-Noetherian chain ring is Noetherian (a maximal submodule `M < N` and `x ∈ N ∖ M` give
     `N = Rx`; `SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition`).
   * `Rᵢ` not local, `Pᵢ = 0`: `Rᵢ` is a domain, Bézout because FGC.
   * `Rᵢ` not local, `Pᵢ ≠ 0` (the torch case): impossible.  `Rᵢ` is arithmetical (its
     localizations are valuation rings), `Pᵢ` is a nonzero prime inside every maximal ideal and is
     not maximal (else `Rᵢ` would be local), and such a ring has no maximal subideal of `Pᵢ`
     (`not_P_176_of_arithCriterion`; Brandal Prop. 5.3(8): `Pᵢ` is divisible by elements off it).
4. *Conclusions.*  Noetherian rings and domains have ACC on annihilators; Noetherian rings and
   Bézout domains are coherent (a nonzero principal ideal of a domain is free).  Both pass to finite
   products (`MP_5_P_89`, `MP_5_P_87`).  In a commutative ring ACC and DCC on annihilators coincide
   (`P90.p89_iff_p90`), and an FGC ring has finite uniform dimension
   (`VamosUniform.P_85_left_of_isFGCRing`), so `R` is Goldie.

Commutativity makes every side the same.  This is the structure theorem (FGC ∧ semi-N ⟺ finite product of semi-N almost
maximal Bézout domains and Noetherian chain rings), of which only the ⟹ half is needed; the Bézout
domain factors here need not be semi-Noetherian for the conclusions.

**Citation.**  W. Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*, Lecture
Notes in Math. 723, Springer 1979, Main Theorem 9.1 (the classification, formalized in this
repository as `IsFGCRing.exists_idempotent_decomposition` + `IsFGCFactor.of_isFGCRing_of_unique_minimalPrime`).
-/

namespace FGCSemiNoetherian

variable {R : Type u} [CommRing R]

/-- A Bézout domain is coherent: a finitely generated ideal is principal, hence `0` or free of
rank one. -/
theorem P_87_left_of_isBezout [IsDomain R] [IsBezout R] : P_87.left R := by
  intro I hI
  obtain ⟨a, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  by_cases ha : a = 0
  · subst ha
    have : Subsingleton (Submodule.span R {(0 : R)}) := by
      rw [Submodule.span_zero_singleton]
      infer_instance
    exact Module.FinitePresentation.of_equiv
      (LinearEquiv.ofSubsingleton (Fin 0 → R) (Submodule.span R {(0 : R)}))
  · exact Module.FinitePresentation.of_equiv (LinearEquiv.toSpanNonzeroSingleton R R a ha)

/-- An FGC ring is arithmetical (its localizations at maximal ideals are valuation rings). -/
theorem arithCriterion_of_isFGCRing (hR : IsFGCRing R) : ArithCriterion R :=
  arithCriterion_of_distrib <| (distrib_iff_forall_localization_total R).mpr fun m _ =>
    (hR.isAlmostMaximalValuation_localization m).1

/-- **The factor step of T_100695.**  An FGC ring with a unique minimal prime that is semi-Noetherian
is Noetherian or a Bézout domain; either way it has ACC on annihilators and is coherent. -/
theorem P_89_P_87_of_factor (hA : IsFGCRing R) {P : Ideal R} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q) (hsn : P_176.left R) :
    P_89.left R ∧ P_87.left R := by
  rcases subsingleton_or_nontrivial R with hs | _
  · have : Finite R := Finite.of_subsingleton
    have : IsNoetherianRing R := inferInstance
    exact ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance, T_11 this⟩
  by_cases hloc : IsLocalRing R
  · have hamv := isAlmostMaximalValuation_of_isFGCRing hA
    have hN : IsNoetherianRing R :=
      SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition hsn
        (f := fun _ : Unit => (⊤ : Ideal R)) (by simp) fun _ J K _ _ => hamv.1 J K
    exact ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian hN, T_11 hN⟩
  by_cases hP0 : P = ⊥
  · subst hP0
    have : IsDomain R := IsDomain.of_bot_isPrime R
    have : IsBezout R := isBezout_of_isFGCRing hA
    exact ⟨P_89_of_isDomain, P_87_left_of_isBezout⟩
  · exfalso
    have hPmax : ¬ P.IsMaximal := fun hPm =>
      hloc (IsLocalRing.of_unique_max_ideal ⟨P, hPm, fun m hm =>
        (hPm.eq_of_le hm.ne_top (hmin m hm.isPrime)).symm⟩)
    exact not_P_176_of_arithCriterion (arithCriterion_of_isFGCRing hA) P hP0
      (fun m hm => hmin m hm.isPrime) hPmax hsn

/-- **Core of T_100695.**  A commutative FGC semi-Noetherian ring has ACC on annihilators and is
coherent. -/
theorem P_89_P_87 (hR : IsFGCRing R) (hsn : P_176.left R) : P_89.left R ∧ P_87.left R := by
  rcases subsingleton_or_nontrivial R with hs | _
  · have : Finite R := Finite.of_subsingleton
    have : IsNoetherianRing R := inferInstance
    exact ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance, T_11 this⟩
  obtain ⟨ι, hι, e, hbij, hleast⟩ := hR.exists_idempotent_decomposition
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hbij.1 (Subsingleton.elim (_ : ∀ i, R ⧸ Ideal.span {1 - e i}) _))
  have hsnpi : P_176.left (∀ i, R ⧸ Ideal.span {1 - e i}) :=
    P_176.well_defined (RingEquiv.ofBijective _ hbij) hsn
  have hfac : ∀ i, P_89.left (R ⧸ Ideal.span {1 - e i}) ∧ P_87.left (R ⧸ Ideal.span {1 - e i}) := by
    intro i
    obtain ⟨P, hP, hmin⟩ := hleast i
    exact P_89_P_87_of_factor (hR.quotient _) hP hmin (by
      classical
      exact PiFactor.left_factor_of_MP_7 (fun i => R ⧸ Ideal.span {1 - e i}) MP_7_P_176 i hsnpi)
  have h89 := MP_5_P_89 (ι := ι) (fun i => R ⧸ Ideal.span {1 - e i}) fun i => (hfac i).1
  have h87 := MP_5_P_87 (ι := ι) (fun i => R ⧸ Ideal.span {1 - e i}) fun i => (hfac i).2
  exact ⟨P_89.well_defined (RingEquiv.ofBijective _ hbij).symm h89,
    P_87.well_defined (RingEquiv.ofBijective _ hbij).symm h87⟩

/-- T_100695 for a commutative ring, all four conclusions on the left. -/
theorem conclusions_left (hR : IsFGCRing R) (hsn : P_176.left R) :
    P_86.left R ∧ P_87.left R ∧ P_89.left R ∧ P_90.left R := by
  obtain ⟨h89, h87⟩ := P_89_P_87 hR hsn
  exact ⟨⟨VamosUniform.P_85_left_of_isFGCRing hR, wellFoundedGT_leftAnnihilatorPoset h89⟩, h87,
    h89, P90.p89_iff_p90.mp h89⟩

end FGCSemiNoetherian

variable {R : Type u} [Ring R]

/-- **T_100695** (matching `T_100695/LOG.yaml`, side codes
`0:1 ∧ 0:168 ∧ 2:176 ⟹ 2:86 ∧ 3:86 ∧ 2:87 ∧ 3:87 ∧ 2:89 ∧ 3:89 ∧ 2:90 ∧ 3:90`):
*commutative ∧ FGC ∧ semi-Noetherian ⟹ Goldie, coherent, ACC and DCC on annihilators.* -/
@[dart_ring_theorem]
theorem T_100695 : P_1 R ∧ P_168 R ∧ P_176.left R →
    (P_86.left R ∧ P_86.right R) ∧ (P_87.left R ∧ P_87.right R) ∧
      (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) := by
  rintro ⟨-, ⟨hc, hfgc⟩, hsn⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨h86, h87, h89, h90⟩ := FGCSemiNoetherian.conclusions_left hfgc hsn
  exact ⟨⟨h86, P_86.well_defined (RingEquiv.toOpposite R) h86⟩,
    ⟨h87, P_87.well_defined (RingEquiv.toOpposite R) h87⟩,
    ⟨h89, P_89.well_defined (RingEquiv.toOpposite R) h89⟩,
    ⟨h90, P_90.well_defined (RingEquiv.toOpposite R) h90⟩⟩

/-- **T_100695, right-handed hypothesis** (side code `3:176`). -/
theorem T_100695_right : P_1 R ∧ P_168 R ∧ P_176.right R →
    (P_86.left R ∧ P_86.right R) ∧ (P_87.left R ∧ P_87.right R) ∧
      (P_89.left R ∧ P_89.right R) ∧ (P_90.left R ∧ P_90.right R) := by
  rintro ⟨h1, h168, hsn⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100695 ⟨h1, h168, P_176.well_defined (RingEquiv.toOpposite R).symm hsn⟩

end DartLean
