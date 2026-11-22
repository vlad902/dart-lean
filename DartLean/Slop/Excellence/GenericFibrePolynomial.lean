module

public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.CommutativeAlgebra.PDescentPolynomial

@[expose] public section

universe u v

namespace DartLean

open Polynomial

/-! # Stacks 07PR with polynomial variables

Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) (Lemma 15.51.5) is stated for
`A = k⟦x₁, …, x_n⟧[y₁, …, y_m]` with `k` of characteristic `p`.  `DartLean/Slop/Excellence/GeomRegularFibre.lean`
proved the case `m = 0` (`genericFibreGeomRegular_mvPowerSeries_charP`); the general statement
`genericFibreGeomRegular_charP` there is now parameterised over any Noetherian regular domain `A`
of characteristic `p` for which Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) holds
(`HasDerivationDetectingNonPow`).

This file supplies 07PH for `A[X]`, using the `PDescentFamily` transfer of
`DartLean/Slop/CommutativeAlgebra/PDescentPolynomial.lean`, and hence 07PR for `k⟦x₁, …, x_n⟧[y]`.  That is the `m = 1`
instance consumed by step 6 of the proof of Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV)
(`hasGeometricallyRegularFormalFibers_polynomial_atPrime`, `DartLean/Slop/Excellence/GRingFiniteType.lean`).

Larger `m` needs no new mathematics: `PDescentFamily.polynomial` applies again to the family it
produces, so `k⟦x⟧[y₁][y₂]…` is covered by iterating `hasDerivationDetectingNonPow_polynomial`.
-/

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) for `A[X]`.**  If `A` carries a
`p`-descent family then so does `A[X]` (`PDescentFamily.polynomial`), hence non-`p`-th-powers over
`A[X]` are detected by derivations. -/
@[stacks 07PH]
theorem hasDerivationDetectingNonPow_polynomial {A : Type u} [CommRing A] [IsDomain A] {p : ℕ}
    [Fact p.Prime] [CharP A p] {ι : Type v} (F : PDescentFamily A p ι) :
    HasDerivationDetectingNonPow A[X] p :=
  F.polynomial.hasDerivationDetectingNonPow

/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) for `A[X]`.**  If `A` is a regular
domain of characteristic `p` carrying a `p`-descent family, then the generic formal fibre of
`A[X]` at every prime is geometrically regular. -/
@[stacks 07PR]
theorem genericFibreGeomRegular_polynomial_charP {A : Type u} [CommRing A] [IsDomain A]
    [IsRegularRing A] {p : ℕ} [Fact p.Prime] [CharP A p] {ι : Type v} (F : PDescentFamily A p ι)
    (𝔭 : Ideal A[X]) [𝔭.IsPrime] :
    GenericFibreGeomRegular A[X] 𝔭 :=
  genericFibreGeomRegular_charP A[X] p (hasDerivationDetectingNonPow_polynomial F) 𝔭

/-! ## The case of Stacks 07PR: `A = k⟦x₁, …, x_n⟧[y]` -/

private theorem isDomain_mvPowerSeries (n : ℕ) (k : Type u) [Field k] :
    IsDomain (MvPowerSeries (Fin n) k) :=
  NoZeroDivisors.to_isDomain _

private theorem charP_mvPowerSeries (n : ℕ) (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (MvPowerSeries (Fin n) k) p :=
  charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin n) (R := k)) p

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) over `k⟦x₁, …, x_n⟧[y]`.** -/
@[stacks 07PH]
theorem hasDerivationDetectingNonPow_polynomial_mvPowerSeries (n : ℕ) (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    HasDerivationDetectingNonPow (MvPowerSeries (Fin n) k)[X] p := by
  have := isDomain_mvPowerSeries n k
  have := charP_mvPowerSeries n k p
  obtain ⟨F⟩ := exists_pDescentFamily_mvPowerSeries n k p
  exact hasDerivationDetectingNonPow_polynomial F

/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) (Lemma 15.51.5) with one
polynomial variable**: for `A = k⟦x₁, …, x_n⟧[y]` with `k` a field of characteristic `p` and
`𝔭 ⊆ A` a prime, the generic formal fibre `A_𝔭^∧ ⊗_A K` is geometrically regular over
`K = Frac A`.

This is the `m = 1` case of Stacks' statement of 15.51.5, which is what step 6 of the proof of
Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV) consumes.  Note that `A` is regular
(Mathlib's `Polynomial.isRegularRing_of_isRegularRing`) but **not** local, which is why
`genericFibreGeomRegular_charP` is stated for a regular ring rather than a regular local ring. -/
@[stacks 07PR]
theorem genericFibreGeomRegular_polynomial_mvPowerSeries_charP (n : ℕ) (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝔭 : Ideal (MvPowerSeries (Fin n) k)[X]) [𝔭.IsPrime] :
    GenericFibreGeomRegular (MvPowerSeries (Fin n) k)[X] 𝔭 := by
  have := isDomain_mvPowerSeries n k
  have := charP_mvPowerSeries n k p
  have : IsRegularRing (MvPowerSeries (Fin n) k) := isRegularRing_of_isRegularLocalRing _
  obtain ⟨F⟩ := exists_pDescentFamily_mvPowerSeries n k p
  exact genericFibreGeomRegular_polynomial_charP F 𝔭

/-! ## Stacks 07PR as stated: `A = k⟦x₁, …, x_n⟧[y₁, …, y_m]` -/

/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) for `A[y₁, …, y_m]`.** -/
@[stacks 07PR]
theorem genericFibreGeomRegular_mvPolynomial_charP {A : Type u} [CommRing A] [IsDomain A]
    [IsRegularRing A] {p : ℕ} [Fact p.Prime] [CharP A p] {ι : Type v} (F : PDescentFamily A p ι)
    (m : ℕ) (𝔭 : Ideal (MvPolynomial (Fin m) A)) [𝔭.IsPrime] :
    GenericFibreGeomRegular (MvPolynomial (Fin m) A) 𝔭 := by
  obtain ⟨G⟩ := exists_pDescentFamily_mvPolynomial F m
  exact genericFibreGeomRegular_charP (MvPolynomial (Fin m) A) p
    G.hasDerivationDetectingNonPow 𝔭

/-- **Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) = Lemma 15.51.5, exactly as
stated**: let `k` be a field of characteristic `p`, let `A = k⟦x₁, …, x_n⟧[y₁, …, y_m]` with
fraction field `K`, and let `𝔭 ⊆ A` be a prime.  Then `A_𝔭^∧ ⊗_A K` is geometrically regular
over `K`. -/
@[stacks 07PR]
theorem genericFibreGeomRegular_mvPolynomial_mvPowerSeries_charP (n m : ℕ) (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝔭 : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) k))) [𝔭.IsPrime] :
    GenericFibreGeomRegular (MvPolynomial (Fin m) (MvPowerSeries (Fin n) k)) 𝔭 := by
  have := isDomain_mvPowerSeries n k
  have := charP_mvPowerSeries n k p
  have : IsRegularRing (MvPowerSeries (Fin n) k) := isRegularRing_of_isRegularLocalRing _
  obtain ⟨F⟩ := exists_pDescentFamily_mvPowerSeries n k p
  exact genericFibreGeomRegular_mvPolynomial_charP F m 𝔭

end DartLean
