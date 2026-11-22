module

public import DartLean.Slop.Products.PiSpectrum
public import Mathlib.RingTheory.FiniteType

@[expose] public section

universe u

namespace DartLean

/-!
# Finite-type **domain** algebras over a **finite** product of commutative rings

Shared infrastructure for the `MP_5` column of the "universally Japanese"/Nagata family
(`PROP_000139`, `PROP_000140`), and for any DART property of the shape

> *for every finite-type `R`-algebra `A` which is a **domain**, `A` satisfies `Q`*.

The content is a single observation:

> **Every finite-type domain algebra over `∏ᵢ Rᵢ` (`ι` finite) is secretly a finite-type domain
> algebra over one of the factors `R j`.**

Indeed the coordinate idempotents `eᵢ = PiSpec.idem R i` satisfy `∑ᵢ eᵢ = 1`, so their images
`fᵢ = algebraMap (∏ᵢRᵢ) A eᵢ` are idempotents of `A` summing to `1 ≠ 0`.  In a *domain* an
idempotent is `0` or `1`, so not all `fᵢ` can vanish and some `f_j = 1`.  Then every power of `e_j`
maps to a unit of `A`, and since `R j` **is** the localization of `∏ᵢRᵢ` away from `e_j`
(`PiSpec.isLocalizationAway_eval`), `IsLocalization.lift` factors the structure map
`∏ᵢRᵢ → A` through `R j`; `Algebra.FiniteType.of_restrictScalars_finiteType` then transports
finite generation.

This is the "domain" analogue of the idempotent splitting used by `MP_5_P_132`/`MP_5_P_134` for
*arbitrary* finite-type algebras: there `A` had to be genuinely decomposed into the pieces
`A ⧸ (1 - fⱼ)`, here the domain hypothesis collapses the decomposition to a single index.

**No infinite analogue.**  The argument uses the *finite* sum `∑ᵢ eᵢ = 1` and nothing else; for an
infinite `ι` the coordinate idempotents do not sum to `1` and a domain quotient of `∏ᵢRᵢ` can sit
over a non-principal ultrafilter on `ι`, i.e. over an *ultraproduct* of the `Rᵢ` rather than over
any single factor.  So this file says nothing about `MP_6`.
-/

/-- **Every finite-type domain algebra over a finite product `∏ᵢ Rᵢ` is a finite-type domain
algebra over a single factor `R j`.**

Stated against an arbitrary predicate `Q` on commutative rings so that it can be reused by every
`MP_5` in the "universally Japanese" family; see the module docstring for the argument.  `ι` is
*not* required to be nonempty: if it were empty then `∏ᵢRᵢ` is the zero ring, `1 = 0` in `A`, and
the `IsDomain A` hypothesis is already contradictory.

The argument uses the finite sum `∑ᵢ PiSpec.idem R i = 1` and therefore **has no infinite
analogue** — it proves nothing about `MP_6`. -/
theorem forall_finiteType_domain_of_forall_factor {ι : Type u} [Finite ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] (Q : ∀ (A : Type u), [CommRing A] → Prop)
    (h : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra (R i) A],
      Algebra.FiniteType (R i) A → IsDomain A → Q A) :
    ∀ (A : Type u) [CommRing A] [Algebra (∀ i, R i) A],
      Algebra.FiniteType (∀ i, R i) A → IsDomain A → Q A := by
  classical
  intro A _ _ hft hdom
  cases nonempty_fintype ι
  -- The images of the coordinate idempotents are idempotents of `A` summing to `1`.
  have hidem : ∀ i, IsIdempotentElem (algebraMap (∀ i, R i) A (PiSpec.idem R i)) := by
    intro i
    change algebraMap (∀ i, R i) A (PiSpec.idem R i) * algebraMap (∀ i, R i) A (PiSpec.idem R i)
      = algebraMap (∀ i, R i) A (PiSpec.idem R i)
    rw [← map_mul, (PiSpec.idem_isIdempotentElem (R := R) i).eq]
  have hsum : (∑ i, algebraMap (∀ i, R i) A (PiSpec.idem R i)) = 1 := by
    rw [← map_sum, PiSpec.sum_idem R, map_one]
  -- In a domain an idempotent is `0` or `1`, and they cannot all be `0` since they sum to `1 ≠ 0`.
  have hexists : ∃ j, algebraMap (∀ i, R i) A (PiSpec.idem R j) = 1 := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hzero : ∀ i, algebraMap (∀ i, R i) A (PiSpec.idem R i) = 0 := fun i =>
      (IsIdempotentElem.iff_eq_zero_or_one.mp (hidem i)).resolve_right (hcon i)
    have : (0 : A) = 1 := by
      rw [← hsum, Finset.sum_congr rfl (fun i _ => hzero i), Finset.sum_const_zero]
    exact zero_ne_one this
  obtain ⟨j, hone⟩ := hexists
  -- `R j` is the localization of `∏ᵢRᵢ` away from `e_j`, and `e_j` maps to the unit `1` of `A`.
  let _ := PiSpec.algEval R j
  have _ := PiSpec.isLocalizationAway_eval R j
  have hunits : ∀ y : Submonoid.powers (PiSpec.idem R j),
      IsUnit (algebraMap (∀ i, R i) A (y : ∀ i, R i)) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hone, one_pow]
    exact isUnit_one
  let _ : Algebra (R j) A :=
    (IsLocalization.lift (M := Submonoid.powers (PiSpec.idem R j)) hunits).toAlgebra
  have _ : IsScalarTower (∀ i, R i) (R j) A :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.lift_eq (M := Submonoid.powers (PiSpec.idem R j)) hunits x).symm
  have _ : Algebra.FiniteType (R j) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType (∀ i, R i) (R j) _
  exact h j A inferInstance hdom

end DartLean
