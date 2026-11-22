module

public import DartLean.Slop.Excellence.GeomRegularFibre

@[expose] public section

namespace DartLean

universe u

open scoped TensorProduct nonZeroDivisors
open Polynomial

-- Force the canonical `ℤ`-algebra structure everywhere, so that the `Derivation ℤ _ _`
-- produced by the 07PE constructions is accepted by `HasTensorDerivation`.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # Geometric regularity of a base-changed algebra, over an arbitrary base ring

This file isolates the *purely field-theoretic* half of the equal-characteristic-`p` induction of
Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) / [07PU](https://stacks.math.columbia.edu/tag/07PU).

The situation is: `A` is a Noetherian domain of characteristic `p` with fraction field `K`, and
`R` is an `A`-algebra.  We want to know that `L ⊗[A] R` is regular for every finite extension
`L / K`.  The two inputs are

* `IsRegularRing (K ⊗[A] R)` — the "generic fibre" itself is regular; and
* `HasTensorDerivation A p K R` — for every finite `M / K` and every `f ∈ M` integral over `A`
  which is not a `p`-th power, the ring `M ⊗[A] R` carries a derivation sending `f` to a unit.

`DartLean.isRegularRing_tensorBase` then concludes.  The proof is Stacks' induction on
`[L : M]` along a purely inseparable tower,
`DartLean.isRegularRing_tensor_purelyInseparable_of_derivation`, here applied with the tensor
base equal to `A` and an arbitrary `A`-algebra `R`.  That generality is what Stacks 15.51.9 needs: there `R = A[x]_𝔮^∧` is a completion of a localization of a
**polynomial ring** over `A`, not of `A` itself, so the tensor product `L ⊗[A] R` is not of the
form `L ⊗[E] E^∧` for any localization `E` of `A`.
-/

/-- **The derivation input.**  For every finite extension `M / K` and every `f ∈ M` which is
integral over `A` and is not a `p`-th power in `M`, the ring `M ⊗[A] R` carries a derivation
sending `f` to a unit.

This is the composite of Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) (existence of a
derivation of a finite `A`-subalgebra of `M` not killing `f`) with Stacks
[07PE](https://stacks.math.columbia.edu/tag/07PE) (extending a derivation through localizations
and completions). -/
def HasTensorDerivation (A : Type u) [CommRing A] (p : ℕ) (K : Type u) [Field K] [Algebra A K]
    (R : Type u) [CommRing R] [Algebra A R] : Prop :=
  ∀ (M : Type u) [Field M] [Algebra A M] [Algebra K M] [IsScalarTower A K M] [Module.Finite K M]
    (f : M), IsIntegral A f → (∀ u : M, u ^ p ≠ f) →
    ∃ Dt : Derivation ℤ (M ⊗[A] R) (M ⊗[A] R), IsUnit (Dt (algebraMap M (M ⊗[A] R) f))

/-- **The purely inseparable induction, over an arbitrary base ring.**

If `L / M` is a finite purely inseparable extension of finite extensions of `K = Frac A`, and
`M ⊗[A] R` is regular, then `L ⊗[A] R` is regular.

This is `DartLean.isRegularRing_tensor_purelyInseparable_of_derivation` with `E = A`. -/
theorem isRegularRing_tensorBase_purelyInseparable
    (A : Type u) [CommRing A] [IsDomain A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    (R : Type u) [CommRing R] [Algebra A R]
    (hD : HasTensorDerivation A p K R)
    (L : Type u) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L] :
    ∀ (d : ℕ) (M : Type u) [Field M] [Algebra A M] [Algebra K M] [IsScalarTower A K M]
      [Algebra M L] [IsScalarTower K M L] [IsScalarTower A M L],
      IsPurelyInseparable M L → Module.finrank M L ≤ d →
      IsRegularRing (M ⊗[A] R) → IsRegularRing (L ⊗[A] R) := by
  intro d M _ _ _ _ _ _ _
  exact isRegularRing_tensor_purelyInseparable_of_derivation A p A R K
    (fun M _ iE _ _ iA iAE _ f hf hnp ↦ by
      -- the two `A`-algebra structures on `M` agree
      obtain rfl : iA = iE := Algebra.algebra_ext _ _ fun r ↦ by
        simpa using @IsScalarTower.algebraMap_apply A A M _ _ _ _ iE iA iAE r
      exact hD M f hf hnp) L d M

/-- **The separable half.**  If `K ⊗[A] R` is regular and `L / K` is finite separable, then
`L ⊗[A] R = L ⊗[K] (K ⊗[A] R)` is regular. -/
theorem isRegularRing_tensorBase_of_separable
    (A : Type u) [CommRing A]
    (K : Type u) [Field K] [Algebra A K]
    (R : Type u) [CommRing R] [Algebra A R] [IsRegularRing (K ⊗[A] R)]
    (L : Type u) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L] [Algebra.IsSeparable K L] :
    IsRegularRing (L ⊗[A] R) := by
  have h := isRegularRing_tensor_of_finite_separable (K := K) (L := L) (K ⊗[A] R)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A K K L R).toRingEquiv

/-- **Geometric regularity of `K ⊗[A] R`.**  If `K ⊗[A] R` is regular and the derivation input
`HasTensorDerivation A p K R` holds, then `L ⊗[A] R` is regular for *every* finite extension
`L / K`.

A finite extension `L / K` factors as `K ⊆ K_s ⊆ L` with `K_s / K` separable and `L / K_s` purely
inseparable; the separable half is `isRegularRing_tensorBase_of_separable` and the purely
inseparable half is `isRegularRing_tensorBase_purelyInseparable`. -/
theorem isRegularRing_tensorBase
    (A : Type u) [CommRing A] [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    (R : Type u) [CommRing R] [Algebra A R] [IsRegularRing (K ⊗[A] R)]
    (hD : HasTensorDerivation A p K R)
    (L : Type u) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L] :
    IsRegularRing (L ⊗[A] R) := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : IsPurelyInseparable ↥(separableClosure K L) L :=
    separableClosure.isPurelyInseparable K L
  have : Algebra.IsSeparable K ↥(separableClosure K L) := separableClosure.isSeparable K L
  have : Module.Finite K ↥(separableClosure K L) :=
    Module.Finite.of_injective ((separableClosure K L).val.toLinearMap)
      (separableClosure K L).val.injective
  have : IsScalarTower A K ↥(separableClosure K L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply A K L x)
  have : IsScalarTower K ↥(separableClosure K L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A ↥(separableClosure K L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsep : IsRegularRing (↥(separableClosure K L) ⊗[A] R) :=
    isRegularRing_tensorBase_of_separable A K R ↥(separableClosure K L)
  exact isRegularRing_tensorBase_purelyInseparable A p K R hD L
    (Module.finrank ↥(separableClosure K L) L) ↥(separableClosure K L) ‹_› le_rfl hsep

end DartLean
