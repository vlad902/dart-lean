module

public import DartLean.Slop.Excellence.FieldExcellent

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # A regular domain of dimension `≤ 1` and characteristic zero is excellent

This is the `ℤ` case of Stacks [07QS](https://stacks.math.columbia.edu/tag/07QS) ("the following
are excellent: fields, Noetherian complete local rings, `ℤ`, Dedekind domains with fraction field
of characteristic zero, and finite type extensions of these"), proved at the generality the
statement actually needs: a **regular Noetherian domain `A` of Krull dimension `≤ 1` with
`CharZero A`**.  The three conjuncts of excellence are established separately.

* **Universally catenary** — for any regular ring at all: regular ⟹ Cohen-Macaulay
  (`isCohenMacaulayLocalRing_of_isRegularLocalRing` prime by prime) ⟹ universally catenary
  (`isUniversallyCatenaryRing_of_isCohenMacaulayRing`, Matsumura 17.9).

* **G-ring** — the formal fibres of `A_𝔭` are handled prime by prime exactly as in
  `hasGeometricallyRegularFormalFibers_atPrime` (Stacks 07PN + 07PS), except that the complete
  local domain `B = A ⧸ (q ∩ A)` occurring there is replaced by a two-case analysis available
  under `Ring.DimensionLEOne`: `q ∩ A` is either `⊥`, in which case `B ≅ A` is a regular domain of
  characteristic zero and Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS)'s
  characteristic-zero branch `genericFibreGeomRegular_of_charZero_of_isRegularRing` applies, or
  maximal, in which case `B` is a *field* — complete local, so
  `genericFibreGeomRegular_of_isAdicComplete` applies.  (In the `ℤ` case these are literally the
  generic point and the fibres over the primes `(p)`.)

* **J-2** — Nagata's criterion `isJ2_of_forall_finiteType_domain_isJ0` (Stacks 07PC), again with a
  two-case analysis, this time on `ker (A → S)` for `S` a finite-type `A`-algebra domain.  If the
  kernel is `⊥` then `Frac S / Frac A` is an essentially-finite-type extension of the *perfect*
  field `Frac A` (characteristic zero), hence formally smooth
  (`Algebra.FormallySmooth.of_perfectField`), and Stacks [07PB]
  (`isJ0_of_isJ0_of_formallySmooth`) transports J-0 from `A` (regular, so J-0) to `S`.  Otherwise
  the kernel is maximal, `A ⧸ ker` is a field, and `S` is a finite-type algebra over a complete
  local ring, so `isJ0_of_finiteType_of_isAdicComplete` applies.

Nothing here is in Mathlib (which has no G-ring/J-2/excellence notions at all).
-/

section Regular

/-- **A regular ring is Cohen-Macaulay** — prime by prime, a regular local ring is
Cohen-Macaulay local. -/
theorem isCohenMacaulayRing_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A] :
    IsCohenMacaulayRing A := by
  refine ⟨fun p hp ↦ ?_⟩
  have := hp
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_localization p
  exact isCohenMacaulayLocalRing_of_isRegularLocalRing

/-- **A regular ring is universally catenary.** -/
theorem isUniversallyCatenaryRing_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A] :
    IsUniversallyCatenaryRing A :=
  have : IsCohenMacaulayRing A := isCohenMacaulayRing_of_isRegularRing A
  isUniversallyCatenaryRing_of_isCohenMacaulayRing (R := A)

end Regular

/-- The quotient of a ring by the zero ideal, as a ring isomorphism. -/
noncomputable def quotientBotRingEquiv (A : Type u) [CommRing A] : A ≃+* (A ⧸ (⊥ : Ideal A)) :=
  RingEquiv.ofBijective (Ideal.Quotient.mk (⊥ : Ideal A))
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩

section GRing

variable (A : Type u) [CommRing A] [IsRegularRing A] [CharZero A] [Ring.DimensionLEOne A]

/-- **The formal fibres of `A_𝔭` are geometrically regular**, for `A` a regular domain of
characteristic zero and Krull dimension `≤ 1`.  See the file header. -/
@[stacks 07QS]
theorem hasGeometricallyRegularFormalFibers_atPrime_of_charZero (p : Ideal A) [p.IsPrime] :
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
  · -- `q` lies over `(0)`: `A ⧸ (q ∩ A) ≅ A`, a regular domain of characteristic zero
    have e : A ≃+* (A ⧸ LocQuot.con (A := A) q) :=
      (quotientBotRingEquiv A).trans (Ideal.quotEquivOfEq h0.symm)
    have : IsRegularRing (A ⧸ LocQuot.con (A := A) q) := IsRegularRing.of_ringEquiv e
    have he : Function.Injective (e.toRingHom) := e.injective
    have : CharZero (A ⧸ LocQuot.con (A := A) q) := (RingHom.charZero_iff he).mp inferInstance
    exact genericFibreGeomRegular_of_charZero_of_isRegularRing _ (LocQuot.img p q) _
      q.ResidueField
  · -- `q` lies over a maximal ideal: `A ⧸ (q ∩ A)` is a field, hence complete local
    have : (LocQuot.con (A := A) q).IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hcon
    let : Field (A ⧸ LocQuot.con (A := A) q) := Ideal.Quotient.field _
    have : IsAdicComplete (maximalIdeal (A ⧸ LocQuot.con (A := A) q))
        (A ⧸ LocQuot.con (A := A) q) :=
      isAdicComplete_maximalIdeal_of_field _
    exact genericFibreGeomRegular_of_isAdicComplete _ (LocQuot.img p q) _ q.ResidueField

/-- **A regular domain of characteristic zero and Krull dimension `≤ 1` is a G-ring.** -/
@[stacks 07QS]
theorem isGrothendieckRing_of_charZero_dimensionLEOne : IsGrothendieckRing A :=
  ⟨inferInstance, fun p _ ↦ hasGeometricallyRegularFormalFibers_atPrime_of_charZero A p⟩

end GRing

section J2

variable (A : Type u) [CommRing A] [IsDomain A] [IsRegularRing A] [CharZero A]
  [Ring.DimensionLEOne A]

/-- **Condition (2) of Stacks [07PC]** for `A` a regular domain of characteristic zero and Krull
dimension `≤ 1`: every finite-type `A`-algebra which is a domain is J-0. -/
theorem isJ0_of_finiteType_of_charZero_dimensionLEOne (S : Type u) [CommRing S] [IsDomain S]
    [Algebra A S] [Algebra.FiniteType A S] : IsJ0 S := by
  classical
  set p : Ideal A := RingHom.ker (algebraMap A S) with hp
  have hpp : p.IsPrime := RingHom.ker_isPrime _
  rcases eq_or_ne p ⊥ with h0 | h0
  · -- `A → S` is injective; `Frac S` is essentially of finite type over the perfect field `Frac A`
    have hinj : Function.Injective (algebraMap A S) := by
      rw [RingHom.injective_iff_ker_eq_bot]; exact h0
    set K := FractionRing A with hK
    set F := FractionRing S with hF
    have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
      ((IsFractionRing.injective S F).comp hinj)
    let : Algebra K F := FractionRing.liftAlgebra A F
    have : IsScalarTower A K F := FractionRing.isScalarTower_liftAlgebra A F
    have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.comp A S F
    have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp (R := A) (S := K) (T := F)
    have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
    have : PerfectField K := PerfectField.ofCharZero
    have : Algebra.FormallySmooth K F := Algebra.FormallySmooth.of_perfectField
    exact isJ0_of_isJ0_of_formallySmooth hinj K F (isJ0_of_isRegularRing A)
  · -- `ker (A → S)` is a maximal ideal, so `S` is a finite-type algebra over a field
    have : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hpp
    let : Field (A ⧸ p) := Ideal.Quotient.field _
    let : Algebra (A ⧸ p) S := (Ideal.Quotient.lift p (algebraMap A S) fun _ ha ↦ ha).toAlgebra
    have : IsScalarTower A (A ⧸ p) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsAdicComplete (maximalIdeal (A ⧸ p)) (A ⧸ p) := isAdicComplete_maximalIdeal_of_field _
    have : Algebra.FiniteType (A ⧸ p) S := Algebra.FiniteType.of_restrictScalars_finiteType A _ S
    exact isJ0_of_finiteType_of_isAdicComplete (A ⧸ p) S

/-- **A regular domain of characteristic zero and Krull dimension `≤ 1` is J-2.** -/
@[stacks 07QS]
theorem isJ2_of_charZero_dimensionLEOne : IsJ2 A :=
  isJ2_of_forall_finiteType_domain_isJ0
    (fun S _ _ _ _ ↦ isJ0_of_finiteType_of_charZero_dimensionLEOne A S)

end J2

end DartLean
