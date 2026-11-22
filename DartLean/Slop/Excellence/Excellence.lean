module

public import DartLean.Slop.Dimension.Catenary
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Excellence.CompleteLocalJ2
public import DartLean.Slop.Completion.MvPowerSeriesComplete
public import MathlibPRs.PR44577.RingTheory.CohenStructureTheorem

@[expose] public section

namespace DartLean

universe u

open IsLocalRing
open scoped TensorProduct

/-! # Excellence machinery: the catenary conjunct for complete local rings

This file supplies the pieces of DART's excellence/quasi-excellence cluster that are actually
assemblable from the vendored mathlib PRs, namely the **universally catenary** conjunct of
`P_136` (excellent) for a complete Noetherian local ring — Matsumura, *Commutative Ring Theory*,
Theorem 29.4(ii): *"A Noetherian complete local ring is a quotient of a regular local ring; in
particular it is universally catenary."*

The route is entirely by assembly:

* `exist_isRegularLocalRing_surjective_of_isAdicComplete` (`MathlibPRs/PR44577`, the Cohen
  structure theorem) writes a complete Noetherian local `R` as a quotient of a regular local
  `S : Type u`;
* `isCohenMacaulayLocalRing_of_isRegularLocalRing` (`MathlibPRs/PR29533`) and
  `IsCohenMacaulayRing.of_isCohenMacaulayLocalRing` (`MathlibPRs/PR26218`) upgrade `S` to a
  Cohen-Macaulay *ring*;
* `isUniversallyCatenaryRing_of_isCohenMacaulayRing` (`DartLean/Slop/Dimension/Catenary.lean`, Matsumura
  17.9) makes `S` universally catenary;
* `IsUniversallyCatenaryRing.of_surjective` below transports that through `S ↠ R`.
-/

/-- **Universal catenarity passes along a surjection.**  If `S ↠ R` then every finite-type
`R`-algebra is a finite-type `S`-algebra, so catenarity of all the latter gives catenarity of all
the former.  (This is the "any quotient of a universally catenary ring is universally catenary"
half of Matsumura 17.9.) -/
theorem IsUniversallyCatenaryRing.of_surjective {S R : Type u} [CommRing S] [CommRing R]
    (f : S →+* R) (hf : Function.Surjective f) (hS : IsUniversallyCatenaryRing S) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  let : Algebra S R := f.toAlgebra
  let : Algebra S A := ((algebraMap R A).comp f).toAlgebra
  have : IsScalarTower S R A := IsScalarTower.of_algebraMap_eq' rfl
  have hSR : Algebra.FiniteType S R := RingHom.FiniteType.of_surjective f hf
  exact hS A (hSR.trans hft)

/-- **A complete Noetherian local ring is universally catenary** (Matsumura, *Commutative Ring
Theory*, Theorem 29.4(ii); Stacks [0AW6](https://stacks.math.columbia.edu/tag/0AW6)).

By the Cohen structure theorem `R` is a quotient of a regular local ring `S`, which is
Cohen-Macaulay local, hence a Cohen-Macaulay ring, hence universally catenary; universal
catenarity descends along the surjection. -/
@[stacks 0AW6]
theorem isUniversallyCatenaryRing_of_isAdicComplete (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] : IsUniversallyCatenaryRing R := by
  obtain ⟨S, _, _, f, hf⟩ := exist_isRegularLocalRing_surjective_of_isAdicComplete R
  have : IsCohenMacaulayLocalRing S := isCohenMacaulayLocalRing_of_isRegularLocalRing
  have : IsCohenMacaulayRing S := IsCohenMacaulayRing.of_isCohenMacaulayLocalRing S
  exact IsUniversallyCatenaryRing.of_surjective f hf
    isUniversallyCatenaryRing_of_isCohenMacaulayRing

/-- **The formal fibres of a complete local ring are geometrically regular** — trivially, because
the completion map is an isomorphism, so every fibre `L ⊗_A Â` is just `L`, a field.

This is the `p = 𝔪` instance of the G-ring condition for a complete local ring; the *substance*
of Matsumura Theorem 32.3 ("a complete Noetherian local ring is a G-ring") is the same statement
for the localizations `A_p` at the other primes, which are no longer complete. -/
theorem hasGeometricallyRegularFormalFibers_of_isAdicComplete (A : Type u) [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] :
    HasGeometricallyRegularFormalFibers A := by
  intro q hq L _ _ hfin
  let : Algebra A L :=
    ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
  have e : (localCompletion A) ≃ₐ[A] A := (AdicCompletion.ofAlgEquiv (maximalIdeal A)).symm
  have E : L ⊗[A] (localCompletion A) ≃ₐ[A] L :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := L)) e).trans
      (Algebra.TensorProduct.rid A A L)
  exact IsRegularRing.of_ringEquiv E.symm.toRingEquiv

/-! ### The G-ring conjunct of `T_359`

Matsumura, *Commutative Ring Theory*, Theorem 32.3 / Stacks
[07PX](https://stacks.math.columbia.edu/tag/07PX)(2): *a Noetherian complete local ring is a
G-ring*.  Under `P_133`'s definition this asks, for **every** prime `p` of `A`, that the formal
fibres of `A_p` be geometrically regular.  The case `p = maximalIdeal A` is free
(`hasGeometricallyRegularFormalFibers_of_isAdicComplete`: there `A_p ≃ A` is its own completion),
so the whole content is concentrated in the primes `p ≠ 𝔪`, where `A_p` is no longer complete.
That residue is isolated below. -/

/-- For a Noetherian complete local ring `A` and a prime `p`, the formal fibres of `A_p` are
geometrically regular.

Together with `hasGeometricallyRegularFormalFibers_of_isAdicComplete` (the case `p = 𝔪`) this is
exactly Grothendieck's theorem that a complete Noetherian local ring is a G-ring (Matsumura
Thm 32.3; Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS),
[07PX](https://stacks.math.columbia.edu/tag/07PX)(2)).  The proof is the assembly in
`DartLean/Slop/Excellence/GeomRegularFibre.lean`; the hypothesis `hp` is not needed. -/
theorem hasGeometricallyRegularFormalFibers_atPrime_of_isAdicComplete (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (p : Ideal A) [p.IsPrime] (_hp : p ≠ maximalIdeal A) :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime p) :=
  hasGeometricallyRegularFormalFibers_atPrime A p

/-- **A complete Noetherian local ring is a G-ring** (Matsumura, *Commutative Ring Theory*,
Theorem 32.3; Stacks [07PX](https://stacks.math.columbia.edu/tag/07PX)(2)).

Proved from the two cases: `p = 𝔪` is `hasGeometricallyRegularFormalFibers_of_isAdicComplete`
(transported along `A ≃ A_𝔪`, since every element outside `𝔪` is already a unit), and `p ≠ 𝔪` is
the open obligation `hasGeometricallyRegularFormalFibers_atPrime_of_isAdicComplete`. -/
theorem isGrothendieckRing_of_isAdicComplete (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] : IsGrothendieckRing A := by
  refine ⟨inferInstance, fun p _ ↦ ?_⟩
  by_cases h : p = maximalIdeal A
  · subst h
    have hu : (maximalIdeal A).primeCompl ≤ IsUnit.submonoid A := by
      intro x hx
      simpa [IsUnit.mem_submonoid_iff] using IsLocalRing.notMem_maximalIdeal.1 hx
    exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'
      (IsLocalization.atUnits A _ hu (S := Localization.AtPrime (maximalIdeal A))).toRingEquiv
      (hasGeometricallyRegularFormalFibers_of_isAdicComplete A)
  · exact hasGeometricallyRegularFormalFibers_atPrime_of_isAdicComplete A p h

/-! ### The J-2 conjunct of `T_359`

Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2): *a Noetherian complete local ring is
J-2*.  The proof is `DartLean.IsJ2.of_isAdicComplete` in `DartLean/Slop/Excellence/CompleteLocalJ2.lean`: it
verifies condition (2) of Nagata's criterion (Stacks
[07PC](https://stacks.math.columbia.edu/tag/07PC)) directly, which for a complete local base is
cheaper than running 07PC's cycle `(3) ⟹ (4) ⟹ (2)`, because condition (4)'s witness is free
there — the integral closure of a complete local domain in a finite extension of its fraction
field is module-finite over it (Stacks 032W) and J-0 (Stacks 07PI).

The Cohen-structure-theorem reduction to the two power series base cases below (`IsJ2` ascends
along a finite-type ring map, and every complete Noetherian local ring is a quotient of a power
series ring over its residue field or over a Cohen ring) is therefore no longer needed; the two
base cases are now *corollaries*, obtained from the general theorem and the fact that a power
series ring in finitely many variables over a Noetherian complete local ring is again one
(`DartLean.isAdicComplete_maximalIdeal_mvPowerSeries`,
`DartLean/Slop/Completion/MvPowerSeriesComplete.lean`). -/

/-- **Equal characteristic zero base case.**  A power series ring in finitely many variables over
a field is J-2.  A special case of Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2),
since such a ring is Noetherian complete local. -/
theorem isJ2_mvPowerSeries_of_field (n : ℕ) (k : Type u) [Field k] :
    IsJ2 (MvPowerSeries (Fin n) k) :=
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) k)) (MvPowerSeries (Fin n) k) :=
    isAdicComplete_maximalIdeal_mvPowerSeries n k
  DartLean.IsJ2.of_isAdicComplete _

/-- **Residue characteristic `p > 0` base case.**  A power series ring in finitely many variables
over a Cohen ring is J-2.  A special case of Stacks
[07PJ](https://stacks.math.columbia.edu/tag/07PJ)(2), since such a ring is Noetherian complete
local. -/
theorem isJ2_mvPowerSeries_of_isCohenRing (n : ℕ) (V : Type u) [CommRing V] [IsDomain V]
    [IsCohenRing V] : IsJ2 (MvPowerSeries (Fin n) V) :=
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) V)) (MvPowerSeries (Fin n) V) :=
    isAdicComplete_maximalIdeal_mvPowerSeries n V
  DartLean.IsJ2.of_isAdicComplete _

end DartLean
