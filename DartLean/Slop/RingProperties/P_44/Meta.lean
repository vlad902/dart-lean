module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_44` (invariant basis number, IBN)

DART records `PROP_000044` as having `MP_2` (matrix rings, `METAPROP_000002`), `MP_3`/`MP_10`
(subrings/center, `METAPROP_000003`/`METAPROP_000010`), `MP_5`/`MP_6` (finite/arbitrary products,
`METAPROP_000005`/`METAPROP_000006`), `MP_12` (polynomial rings, `METAPROP_000012`), and `MP_14`
(power series rings, `METAPROP_000014`). `PROP_000044` has no recorded `METAPROP_000001` (Morita
invariance), so `MP_2` needs the direct matrix argument `invariantBasisNumber_matrix`
(`DartLean/Slop/Regular/OreIBN.lean`) rather than the generic `MP_2_of_MP_1` bridge.

Every fact here ultimately factors through the one workhorse
`invariantBasisNumber_of_ringHom : (R →+* S) → [InvariantBasisNumber S] → InvariantBasisNumber R`
(`DartLean/Slop/Regular/OreIBN.lean`): IBN transfers *backwards* along any ring homomorphism, without
needing it to be injective, surjective, or `R`/`S` to be commutative. Subrings (`MP_3`), the
constant-coefficient maps `R[X] →+* R` / `R⟦X⟧ →+* R` (`MP_12`/`MP_14`), and even the evaluation
map on an arbitrary product `∀ i, R i →+* R i₀` (`MP_6`) are all instances of this. -/

/-- **Matrix rings.** Direct, via `invariantBasisNumber_matrix` (`Matrix.comp`-based flattening of
an invertible pair over `Mₖ(R)` into one over `R`); no Morita bridge is available since DART does
not record `METAPROP_000001` for `PROP_000044`. -/
@[dart_metaproperty]
theorem MP_2_P_44 : MP_2 P_44 := by
  dsimp [MP_2, P_44, RingProperty.left]
  intro R _ n hn h
  exact invariantBasisNumber_matrix hn

/-- **Subrings.** The inclusion `S.subtype : S →+* R` pulls `InvariantBasisNumber R` back to `S`
via `invariantBasisNumber_of_ringHom`. -/
@[dart_metaproperty]
theorem MP_3_P_44 : MP_3 P_44 := by
  dsimp [MP_3, P_44, RingProperty.left]
  intro R _ S h
  exact invariantBasisNumber_of_ringHom S.subtype

/-- **The center.** A free specialization of `MP_3_P_44` via the generic `MP_10_of_MP_3` bridge:
the center is a subring. -/
@[dart_metaproperty]
theorem MP_10_P_44 : MP_10 P_44 := MP_10_of_MP_3 MP_3_P_44

/-- **Arbitrary products.** Only *one* factor needs IBN: the evaluation ring hom
`Pi.evalRingHom R i₀ : (∀ i, R i) →+* R i₀` at any single index `i₀` (using `Nonempty ι` to pick
one) pulls `InvariantBasisNumber (R i₀)` back to the whole product via
`invariantBasisNumber_of_ringHom`. DART's own `MP_6` hypothesis asks for every factor to have IBN,
which is stronger than what this proof actually uses. -/
@[dart_metaproperty]
theorem MP_6_P_44 : MP_6 P_44 := by
  dsimp [MP_6, P_44, RingProperty.left]
  intro ι _ R _ hR
  have := hR (Classical.arbitrary ι)
  exact invariantBasisNumber_of_ringHom (Pi.evalRingHom R (Classical.arbitrary ι))

/-- **Finite products.** A free specialization of `MP_6_P_44` via the generic `MP_5_of_MP_6`
bridge. -/
@[dart_metaproperty]
theorem MP_5_P_44 : MP_5 P_44 := MP_5_of_MP_6 MP_6_P_44

/-- **Polynomial rings.** The constant-coefficient ring hom `Polynomial.constantCoeff : R[X] →+* R`
(valid for any, possibly noncommutative, semiring `R`) pulls `InvariantBasisNumber R` back to
`R[X]` via `invariantBasisNumber_of_ringHom`. -/
@[dart_metaproperty]
theorem MP_12_P_44 : MP_12 P_44 := by
  dsimp [MP_12, P_44, RingProperty.left]
  intro R _ h
  exact invariantBasisNumber_of_ringHom Polynomial.constantCoeff

/-- **Power series rings.** Same argument as `MP_12_P_44`, using
`PowerSeries.constantCoeff : R⟦X⟧ →+* R` instead. -/
@[dart_metaproperty]
theorem MP_14_P_44 : MP_14 P_44 := by
  dsimp [MP_14, P_44, RingProperty.left]
  intro R _ h
  exact invariantBasisNumber_of_ringHom PowerSeries.constantCoeff


/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000044`).

`MP_9` only ever evaluates a property on *commutative* rings, and a **nontrivial** commutative
ring has invariant basis number (Mathlib's
`invariantBasisNumber_of_nontrivial_of_commRing`, via a maximal ideal and dimension over the
residue field).  `MP_9`'s standing `Nontrivial (Localization S)` hypothesis is exactly what makes
this work — and it is load-bearing, since the zero ring does *not* have IBN.  The hypothesis on
`R` is unused. -/
@[dart_metaproperty]
theorem MP_9_P_44 : MP_9 P_44 := by
  dsimp [MP_9, P_44, RingProperty.left]
  intro R _ S _ _
  infer_instance

/-- DaRT-unrecorded: `PROP_000044` (IBN) **satisfies** `METAPROP_000011` (is local), since the
conclusion concerns a nontrivial commutative ring, which always has IBN
(`invariantBasisNumber_of_nontrivial_of_commRing`); the hypothesis is unused. -/
@[dart_metaproperty]
theorem MP_11_P_44 : MP_11 P_44 := by
  dsimp [MP_11, P_44, RingProperty.left]
  intro R _ _ _
  infer_instance

/-- DaRT-unrecorded: `PROP_000044` (IBN) **satisfies** `METAPROP_000015` (f.g. algebras): the
algebra is required to be nontrivial and commutative, hence has IBN. -/
@[dart_metaproperty]
theorem MP_15_P_44 : MP_15 P_44 := by
  dsimp [MP_15, P_44, RingProperty.left]
  intro R _ A _ _ _ _ _
  infer_instance

end DartLean
