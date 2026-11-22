module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.Algebra.Star.Pi
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesOpposite

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_163` ("involutive / `*`-ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000163`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000163`).

Degenerate: *every* commutative ring carries an involution (the identity, `starRingOfComm`), and
the center of any ring is commutative, so the hypothesis on `R` is never used. -/
theorem P_163_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_163 R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨starRingOfComm⟩

@[dart_metaproperty]
theorem MP_10_P_163 : MP_10 P_163 :=
  MP_10_of_forall_isMulCommutative P_163 P_163_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000163`).

Degenerate, exactly as `MP_10_P_163` above: every commutative ring is involutive, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_163 : MP_9 P_163 :=
  MP_9_of_forall_isMulCommutative P_163 P_163_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused (`P_163_of_isMulCommutative`). (`MP_13` is now
stated for noncommutative completions and is **refuted**: `not_MP_13_P_163` in
`MetaRefutations.lean`.) -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000163`).  Degenerate, exactly as `MP_9_P_163`/`MP_10_P_163`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_163 : MP_11 P_163 :=
  MP_11_of_forall_isMulCommutative P_163 P_163_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000163`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_163 : MP_15 P_163 :=
  MP_15_of_forall_isMulCommutative P_163 P_163_of_isMulCommutative

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000163`).  (Equational-identity family.)

An involution is chosen coordinatewise: `Classical.choice` on each `Nonempty (StarRing (R i))`
gives a family of instances, and Mathlib's `Pi` instance (`Mathlib/Algebra/Star/Pi.lean`) already
assembles them into a `StarRing (∀ i, R i)` acting coordinatewise.  The `star`-axioms are
checked pointwise, so nothing about the index type is needed. -/
@[dart_metaproperty]
theorem MP_6_P_163 : MP_6.{u} P_163 := by
  dsimp [MP_6, P_163, RingProperty.left]
  intro ι _ R _ h
  let _ : ∀ i, StarRing (R i) := fun i => Classical.choice (h i)
  exact ⟨inferInstance⟩

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000163`) —
immediate from the stronger `MP_6_P_163`. -/
@[dart_metaproperty]
theorem MP_5_P_163 : MP_5.{u} P_163 := MP_5_of_MP_6 MP_6_P_163

/-! ### Matrix rings (`MP_2`) — **TRUE** -/

/-- **Matrix rings.**  DART-unrecorded (`METAPROP_000002` has no record for `PROP_000163`).

The **conjugate transpose** `A ↦ Aᴴ`, `(Aᴴ)ᵢⱼ = star (Aⱼᵢ)`.  This is `MP_2_P_162`'s map with
`σ = star`, and the extra involutivity is free: `(Aᴴ)ᴴ = A` entrywise because `star (star x) = x`,
so conjugate-transposition is an involution on `Mₙ(R)` exactly when `star` is one on `R`.  Mathlib
already packages the whole verification as the instance
`StarRing (Matrix n n α)` (`Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean`), so the proof is to
choose an involution on `R` and read off the induced one.

Note this is genuinely stronger than `MP_2_P_162`: an arbitrary anti-automorphism of `R` need not
square to the identity, but the conjugate transpose of an *involution* always does.  Classical:
Knus–Merkurjev–Rost–Tignol, *The Book of Involutions*, AMS Colloq. Publ. **44**, §2.A — the
transpose involution on `Mₙ(R)` twisted by an involution of the coefficient ring, the basic source
of involutions of the first and second kind on central simple algebras. -/
@[dart_metaproperty]
theorem MP_2_P_163 : MP_2.{u} P_163 := by
  dsimp [MP_2, P_163, RingProperty.left]
  intro R _ n _ h
  let _ : StarRing R := Classical.choice h
  exact ⟨inferInstance⟩

/-! ## Polynomial and power series rings

**DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` has no record for `PROP_000163`).**

Both true: an involution acts coefficientwise (`X` is central, so reversing a product only
reverses the convolution, which is symmetric under `(i, j) ↦ (j, i)`).  The `StarRing R[X]` /
`StarRing R⟦X⟧` structures are built in `DartLean/Slop/Polynomial/PolynomialPowerSeriesOpposite.lean`
(`polynomialStarRing`, `powerSeriesStarRing`) as the composite of the coefficientwise
`starRingEquiv : R ≃+* Rᵐᵒᵖ` with the opposite-ring identification, which makes `star_mul` and
`star_add` free and leaves only the (coefficientwise) involutivity to check.  Mathlib has neither
structure. -/

/-- **Polynomial rings.**  DART-unrecorded.
An involution of `R` extends coefficientwise to one of `R[X]`. -/
@[dart_metaproperty]
theorem MP_12_P_163 : MP_12 P_163 := by
  dsimp [MP_12, P_163, RingProperty.left]
  rintro R _ ⟨sr⟩
  let := sr
  exact ⟨polynomialStarRing R⟩

/-- **Power series rings.**  DART-unrecorded.
An involution of `R` extends coefficientwise to one of `R⟦X⟧`. -/
@[dart_metaproperty]
theorem MP_14_P_163 : MP_14 P_163 := by
  dsimp [MP_14, P_163, RingProperty.left]
  rintro R _ ⟨sr⟩
  let := sr
  exact ⟨powerSeriesStarRing R⟩

end DartLean
