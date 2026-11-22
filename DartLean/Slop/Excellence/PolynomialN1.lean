module

public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

universe u

namespace DartLean

open Polynomial

/-! # N-1 passes to polynomial rings

**Stacks [032O](https://stacks.math.columbia.edu/tag/032O)** (Algebra, Lemma 10.161.13), first
half: *if `R` is a domain whose integral closure `R'` in its fraction field is a finite
`R`-module, then the same holds for `R[X]`.*

The proof is the classical one and needs **no Noetherian hypothesis** (Stacks states the lemma for
a Noetherian domain, but neither half of the argument below uses it):

* `R'[X]` is a finite `R[X]`-module and is integral over `R[X]` (`Polynomial.isIntegral_iff_isIntegral_coeff`);
* `R'` is integrally closed with fraction field `K`, so `R'[X]` is integrally closed
  (Mathlib's `@[stacks 030A]` instance);
* `K[X]` is the localization of `R[X]` at `C '' R⁰` (`Polynomial.isLocalization`), so the fraction
  field `L` of `R[X]` is also the fraction field of `K[X]`, and — since `R[X] ⊆ R'[X] ⊆ K[X] ⊆ L`
  — of `R'[X]` as well;
* hence `R'[X]` **is** the integral closure of `R[X]` in `L`, and it is a finite module.

`MP_12` infrastructure (`P_137`). -/

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

section

variable (R : Type u) [CommRing R] [IsDomain R]

/-- `C` maps nonzerodivisors of a domain `R` to nonzerodivisors of `R[X]`. -/
theorem map_C_le_nonZeroDivisors :
    (nonZeroDivisors R).map (C : R →+* R[X]) ≤ nonZeroDivisors R[X] := by
  rintro _ ⟨r, hr, rfl⟩
  have hr' : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hr')

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable (L : Type u) [Field L] [Algebra R[X] L] [IsFractionRing R[X] L]

/-- The canonical map `K[X] →+* L` for `K` a fraction field of `R` and `L` one of `R[X]`:
`K[X]` is a localization of `R[X]` (`Polynomial.isLocalization`) at a submonoid of
nonzerodivisors, all of which are already invertible in `L`. -/
noncomputable def fracPolyToFracPoly : K[X] →+* L :=
  IsLocalization.lift (M := (nonZeroDivisors R).map (C : R →+* R[X])) (S := K[X])
    (g := algebraMap R[X] L)
    (fun y => IsLocalization.map_units L ⟨(y : R[X]), map_C_le_nonZeroDivisors R y.property⟩)

theorem fracPolyToFracPoly_comp :
    (fracPolyToFracPoly R K L).comp (algebraMap R[X] K[X]) = algebraMap R[X] L :=
  IsLocalization.lift_comp _

end

/-- **Stacks [032O](https://stacks.math.columbia.edu/tag/032O), first half** (Algebra, Lemma
10.161.13): the integral closure of `R[X]` in its fraction field is a finite `R[X]`-module as soon
as the integral closure of `R` in its fraction field is a finite `R`-module.  No Noetherian
hypothesis is needed. -/
@[stacks 032O]
theorem module_finite_integralClosure_polynomial (R : Type u) [CommRing R] [IsDomain R]
    (h : Module.Finite R ↥(integralClosure R (FractionRing R))) :
    Module.Finite R[X] ↥(integralClosure R[X] (FractionRing R[X])) := by
  set K := FractionRing R with hK
  set L := FractionRing R[X] with hL
  set A := ↥(integralClosure R K) with hA
  -- `A` is an integrally closed domain with fraction field `K`.
  have : IsFractionRing A K := integralClosure.isFractionRing_of_finite_extension (A := R) K K
  have : IsIntegrallyClosed A := integralClosure.isIntegrallyClosedOfFiniteExtension (L := K) K
  have : IsIntegrallyClosed A[X] := inferInstance
  -- `L` is also a fraction field of `K[X]`.
  let : Algebra K[X] L := (fracPolyToFracPoly R K L).toAlgebra
  have : IsScalarTower R[X] K[X] L :=
    IsScalarTower.of_algebraMap_eq' (fracPolyToFracPoly_comp R K L).symm
  have : IsFractionRing K[X] L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      ((nonZeroDivisors R).map (C : R →+* R[X])) K[X] L
  -- `A[X] → K[X] → L`.
  have hAK : Function.Injective (algebraMap A K) := Subtype.val_injective
  let : Algebra A[X] L := ((algebraMap K[X] L).comp (algebraMap A[X] K[X])).toAlgebra
  have halg : algebraMap A[X] L = (algebraMap K[X] L).comp (algebraMap A[X] K[X]) :=
    RingHom.algebraMap_toAlgebra _
  have hinj : Function.Injective (algebraMap A[X] L) := by
    rw [halg]
    exact (IsFractionRing.injective K[X] L).comp (Polynomial.map_injective _ hAK)
  have : IsScalarTower R[X] A[X] L := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [halg, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R[X] A[X] K[X],
      ← IsScalarTower.algebraMap_eq R[X] K[X] L]
  -- `L` is a fraction field of `A[X]` too.
  have : FaithfulSMul A[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsFractionRing A[X] L := by
    refine IsFractionRing.of_field A[X] L (fun z => ?_)
    obtain ⟨x, y, hy, hz⟩ := IsFractionRing.div_surjective (A := R[X]) (K := L) z
    refine ⟨algebraMap R[X] A[X] x, algebraMap R[X] A[X] y, ?_⟩
    rw [← IsScalarTower.algebraMap_apply R[X] A[X] L x,
      ← IsScalarTower.algebraMap_apply R[X] A[X] L y]
    exact hz.symm
  -- `A[X]` is a finite `R[X]`-module.
  have : Algebra.FiniteType R A := Module.Finite.finiteType A
  have : Algebra.FiniteType R A[X] := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType R[X] A[X] := Algebra.FiniteType.of_restrictScalars_finiteType R R[X] A[X]
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hAK
  have : Algebra.IsIntegral R[X] A[X] := by
    refine ⟨fun f => Polynomial.isIntegral_iff_isIntegral_coeff.mpr (fun n => ?_)⟩
    exact isIntegral_algebraMap_iff.mp (f.coeff n).property
  have hfin : Module.Finite R[X] A[X] := Algebra.IsIntegral.finite (R := R[X]) (A := A[X])
  -- `A[X]` is the integral closure of `R[X]` in `L`.
  have : IsIntegralClosure A[X] R[X] L := by
    refine ⟨hinj, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · exact IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := A[X]))
    · rintro ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := R[X]) y).map (IsScalarTower.toAlgHom R[X] A[X] L)
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv R[X] A[X] L ↥(integralClosure R[X] L)).toLinearEquiv

end DartLean
