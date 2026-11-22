module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_35` ("reversible")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000035`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000035`).

Degenerate: *every* commutative ring is reversible, and the center of any ring is commutative,
so the hypothesis on `R` is never used. -/
theorem P_35_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_35 R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro a b hab
    rwa [mul_comm]

@[dart_metaproperty]
theorem MP_10_P_35 : MP_10 P_35 :=
  MP_10_of_forall_isMulCommutative P_35 P_35_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000035`).

Degenerate, exactly as `MP_10_P_35` above: every commutative ring is reversible, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_35 : MP_9 P_35 :=
  MP_9_of_forall_isMulCommutative P_35 P_35_of_isMulCommutative

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000035`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_35` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_35 : MP_7 P_35 := by
  dsimp [MP_7, P_35, RingProperty.left]
  intro R _ e he h a b hab
  exact Corner.val_inj he (h a.val b.val (congrArg Subtype.val hab))

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000035`).

Reversibility (`a * b = 0 → b * a = 0`) only mentions `*` and `0`, both of which the corner
inherits from `R` on the nose, so the implication restricts.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_35 : MP_8 P_35 := MP_8_of_MP_7 MP_7_P_35

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since reversibility holds for every commutative
ring (`P_35_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is *not* free:
the completion `NCAdicCompletion` of a noncommutative ring need not be commutative, and it is
refuted (`not_MP_13_P_35` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000035`).  Degenerate, exactly as `MP_9_P_35`/`MP_10_P_35`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_35 : MP_11 P_35 :=
  MP_11_of_forall_isMulCommutative P_35 P_35_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000035`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_35 : MP_15 P_35 :=
  MP_15_of_forall_isMulCommutative P_35 P_35_of_isMulCommutative

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000035`).

Reversibility, `a * b = 0 → b * a = 0`, is a purely universal elementwise implication: both the
hypothesis and the conclusion are equations in `∏ R i`, hence hold iff they hold in every
coordinate.  No existential witness has to be chosen, so neither `Classical.choice` nor any
finiteness of the index type is used. -/
@[dart_metaproperty]
theorem MP_6_P_35 : MP_6.{u} P_35 := by
  dsimp [MP_6, P_35, RingProperty.left]
  intro ι _ R _ h a b hab
  funext i
  simpa using h i (a i) (b i) (by simpa using congrFun hab i)

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000035`) —
immediate from the stronger `MP_6_P_35`. -/
@[dart_metaproperty]
theorem MP_5_P_35 : MP_5.{u} P_35 := MP_5_of_MP_6 MP_6_P_35

/-- **Subrings.**  DART-unrecorded (`METAPROP_000003` has no record for `PROP_000035`).

Reversibility is a *purely universal* elementwise implication `a * b = 0 → b * a = 0` with no
existential witness anywhere, so it restricts to a subring for free: the quantifiers over
`a, b : S` are sub-quantifiers of those over `R`, and both `*` and `0` are computed the same way
in `S` as in `R` (the inclusion `S.subtype` is an injective ring hom). -/
@[dart_metaproperty]
theorem MP_3_P_35 : MP_3 P_35 := by
  dsimp [MP_3, P_35, RingProperty.left]
  intro R _ S h a b hab
  have hab' : (a : R) * (b : R) = 0 := by
    have := congrArg (Subring.subtype S) hab
    simpa using this
  exact Subtype.ext (by simpa using h (a : R) (b : R) hab')


end DartLean
