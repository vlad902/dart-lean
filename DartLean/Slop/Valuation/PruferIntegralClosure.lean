module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.TauCetiBridge.Prufer
public import DartLean.Slop.Valuation.Prufer
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.RingTheory.PruferDomain.Overring
public import TauCeti.RingTheory.PruferDomain.Localization

@[expose] public section

/-!
# Prüfer domains: quotients, integral closures, N-2 localizations

`IsPrufer D` (every finitely generated ideal is projective, the formulation of `P_112`) and its
stability under quotients by primes and integral closure in algebraic extensions, plus
Stacks 032G (localizations of N-2 domains are N-2).
-/

universe u

namespace DartLean

open IsLocalRing

/-- **Prüfer domain** (the repo's formulation, cf. `T_100336`): every finitely generated ideal
is projective. -/
abbrev IsPrufer (D : Type u) [CommRing D] : Prop :=
  ∀ I : Ideal D, I.FG → Module.Projective D I

/-- On a domain, our `IsPrufer` agrees with TauCeti's `IsPruferDomain`. -/
theorem IsPrufer_iff {D : Type u} [CommRing D] [IsDomain D] :
    IsPrufer D ↔ TauCeti.IsPruferDomain D := by
  constructor
  · intro hpr
    have hflat : ∀ I : Ideal D, I.FG → Module.Flat D I := fun I hI => by
      have := hpr I hI
      infer_instance
    exact ((TauCeti.isPruferDomain_tfae_flat (R := D)).out 1 3).mpr hflat
  · intro hPrufer
    have := hPrufer
    intro I hI
    have : Module.Finite D I := Module.Finite.iff_fg.mpr hI
    have : Module.IsTorsionFree D I := Submodule.instIsTorsionFree I
    infer_instance

/-!
## Prüfer and N-2 basics

Existing API: `valuationRing_localization_atPrime`, `projective_of_fg_of_localization_valuationRing`
(`DartLean/Slop/Valuation/Prufer.lean`), Mathlib `Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal`.

Exported:

* `isPrufer_quotient` — `D/𝔭` is Prüfer (its localizations are quotients of valuation rings).
* `isPrufer_integralClosure` — the integral closure of a Prüfer domain in an algebraic extension
  of its fraction field is Prüfer (via TauCeti's `isPruferDomain_integralClosure`).
* `isIntegrallyClosed_of_isPrufer`.
* `IsN2.localization` — Stacks 032G: localizations of N-2 domains are N-2.
* `isAlgClosed_fractionRing_localization`, `isPrufer_of_valuationRing` — small transfer lemmas.
-/

open IsLocalRing Finset

/-- Quotients of Prüfer domains by primes are Prüfer. -/
theorem isPrufer_quotient {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (𝔭 : Ideal D) [𝔭.IsPrime] : IsPrufer (D ⧸ 𝔭) := by
  intro I hI
  refine projective_of_fg_of_localization_valuationRing (R := D ⧸ 𝔭) (fun 𝔫 h𝔫 => ?_) I hI
  have hm : (𝔫.comap (Ideal.Quotient.mk 𝔭)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have := h𝔫.isPrime
  have := hm.isPrime
  have hV := valuationRing_localization_atPrime hpr (𝔫.comap (Ideal.Quotient.mk 𝔭))
  have hdom : IsDomain (Localization.AtPrime 𝔫) :=
    IsLocalization.isDomain_localization 𝔫.primeCompl_le_nonZeroDivisors
  refine Function.Surjective.valuationRing (Localization.localRingHom
    (𝔫.comap (Ideal.Quotient.mk 𝔭)) 𝔫 (Ideal.Quotient.mk 𝔭) rfl) ?_
  intro y
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔫.primeCompl y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : D ⧸ 𝔭)
  have hts : t ∈ (𝔫.comap (Ideal.Quotient.mk 𝔭)).primeCompl := by
    intro h; apply s.property; rw [← ht]; exact h
  refine ⟨IsLocalization.mk' _ a ⟨t, hts⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr

/-- The integral closure of a Prüfer domain in an algebraic extension of its fraction
field is a Prüfer domain. -/
theorem isPrufer_integralClosure {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (L : Type u) [Field L] [Algebra D L] [Algebra (FractionRing D) L]
    [IsScalarTower D (FractionRing D) L] [Algebra.IsAlgebraic (FractionRing D) L]
    (hinj : Function.Injective (algebraMap D L)) :
    IsPrufer (integralClosure D L) := by
  have : TauCeti.IsPruferDomain D := (IsPrufer_iff).mp hpr
  have : FaithfulSMul D L := (faithfulSMul_iff_algebraMap_injective D L).mpr hinj
  exact (IsPrufer_iff).mpr (TauCeti.isPruferDomain_integralClosure (R := D) L)

/-- Prüfer domains are integrally closed. -/
theorem isIntegrallyClosed_of_isPrufer {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) : IsIntegrallyClosed D := by
  have : TauCeti.IsPruferDomain D := (IsPrufer_iff).mp hpr
  exact TauCeti.IsPruferDomain.isIntegrallyClosed

/-- **Stacks 032G.** A localization of an N-2 domain is N-2. -/
@[stacks 032G]
theorem IsN2.localization {R : Type u} [CommRing R] [IsDomain R] (h : IsN2 R) (S : Submonoid R)
    (hS : S ≤ nonZeroDivisors R) : IsN2 (Localization S) := by
  intro K _ _ _ L _ _ _ _ hfin
  let _ : Algebra R K := ((algebraMap (Localization S) K).comp (algebraMap R (Localization S))).toAlgebra
  have : IsScalarTower R (Localization S) K := .of_algebraMap_eq (fun _ => rfl)
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  have hinjS : Function.Injective (algebraMap R (Localization S)) := IsLocalization.injective _ hS
  have : IsFractionRing R K := by
    have h1 := IsLocalization.localization_localization_isLocalization_of_has_all_units S
      (nonZeroDivisors (Localization S)) K (fun x hx => hx.mem_nonZeroDivisors)
    have h2 : (nonZeroDivisors (Localization S)).comap (algebraMap R (Localization S)) = nonZeroDivisors R := by
      ext x
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact (map_ne_zero_iff _ hinjS)
    rw [h2] at h1
    exact h1
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (Localization S) L := .of_algebraMap_eq (fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply (Localization S) K L])
  have hB := h K L hfin
  have hinj : Function.Injective (algebraMap R L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have : IsLocalization (Algebra.algebraMapSubmonoid L S) L := by
    refine IsLocalization.of_le_isUnit (S := Algebra.algebraMapSubmonoid L S) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have : s = 0 := hinj (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.coe_ne_zero ⟨s, hS hs⟩ this
  let _ : Algebra (integralClosure R L) (integralClosure (Localization S) L) :=
    ((algebraMap (integralClosure R L) L).codRestrict
      (integralClosure (Localization S) L).toSubring (fun x => by
        have : IsIntegral (Localization S) (x : L) := x.property.tower_top (R := R)
        exact this)).toAlgebra
  have : IsScalarTower (integralClosure R L) (integralClosure (Localization S) L) L :=
    .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (integralClosure R L) (integralClosure (Localization S) L) :=
    .of_algebraMap_eq (fun x => Subtype.ext rfl)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) S)
      (integralClosure (Localization S) L) := by
    apply IsLocalization.integralClosure (S := L) (Rf := Localization S) (Sf := L)
  exact Module.Finite.of_isLocalization R (integralClosure R L) S

/-- Localizations of a domain with algebraically closed fraction field have algebraically
closed fraction field. -/
theorem isAlgClosed_fractionRing_localization {D : Type u} [CommRing D] [IsDomain D]
    [IsAlgClosed (FractionRing D)] (S : Submonoid D) (hS : S ≤ nonZeroDivisors D)
    [IsDomain (Localization S)] : IsAlgClosed (FractionRing (Localization S)) := by
  let f : Localization S →+* FractionRing D := IsLocalization.lift (M := S)
    (g := algebraMap D (FractionRing D)) (fun s => IsLocalization.map_units _ ⟨s.val, hS s.property⟩)
  let _ : Algebra (Localization S) (FractionRing D) := f.toAlgebra
  have : IsScalarTower D (Localization S) (FractionRing D) :=
    .of_algebraMap_eq (fun x => (IsLocalization.lift_eq (M := S) _ x).symm)
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (Localization S) (FractionRing D)
  exact IsAlgClosed.of_ringEquiv (FractionRing D) _
    (IsLocalization.algEquiv (nonZeroDivisors (Localization S)) (FractionRing D) (FractionRing (Localization S))).toRingEquiv

/-- Valuation rings are Prüfer. -/
theorem isPrufer_of_valuationRing (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] :
    IsPrufer V :=
  (IsPrufer_iff).mpr inferInstance

end DartLean
