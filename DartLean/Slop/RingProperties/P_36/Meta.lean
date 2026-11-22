module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_36.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_36` (symmetric: `a * b * c = 0 → a * c * b = 0`)

DART records `MP_3` (subrings) and `MP_10` (center, via the generic `MP_10_of_MP_3` bridge). -/

/-- **Subrings.** For `S : Subring R` and `a b c : S` with `a * b * c = 0` in `S`, push the
hypothesis through the (injective) inclusion `S.subtype : S →+* R` to get `↑a * ↑b * ↑c = 0` in
`R`, apply `R`'s symmetry, then pull `↑a * ↑c * ↑b = 0` back along `S.subtype`'s injectivity. -/
@[dart_metaproperty]
theorem MP_3_P_36 : MP_3 P_36 := by
  dsimp [MP_3, P_36, RingProperty.left]
  intro R _ S hR a b c habc
  have h1 : (a : R) * (b : R) * (c : R) = 0 := by
    have := congrArg (S.subtype) habc
    simpa using this
  have h2 := hR (a : R) (b : R) (c : R) h1
  refine S.subtype_injective ?_
  simpa using h2

@[dart_metaproperty]
theorem MP_10_P_36 : MP_10 P_36 := MP_10_of_MP_3 MP_3_P_36

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000036`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_36` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_36 : MP_7 P_36 := by
  dsimp [MP_7, P_36, RingProperty.left]
  intro R _ e he h a b c habc
  exact Corner.val_inj he (h a.val b.val c.val (congrArg Subtype.val habc))

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000036`).

Symmetry (`a * b * c = 0 → a * c * b = 0`) only mentions `*` and `0`, both inherited by the corner
verbatim.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_36 : MP_8 P_36 := MP_8_of_MP_7 MP_7_P_36

/-! ### Localizations (`MP_9`) -/

/-- Every commutative ring is symmetric: `a * b * c = a * c * b` outright. -/
theorem P_36_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_36 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro a b c h
  rwa [mul_assoc, mul_comm c b, ← mul_assoc]

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000036`).

Degenerate but real: `MP_9` only ever evaluates a property on *commutative* rings, and symmetry
is automatic there (`a * c * b = a * b * c` on the nose), so `Localization S` — commutative
whenever `R` is — satisfies `P_36` with the hypothesis on `R` unused.  This is the
"commutative shadow" test in its most degenerate form: the shadow of "symmetric" is
"all commutative rings".  See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_36 : MP_9 P_36 :=
  MP_9_of_forall_isMulCommutative P_36 P_36_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property holds for every commutative
ring (`P_36_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is *not* free:
the completion `NCAdicCompletion` of a noncommutative ring need not be commutative, and it is
refuted (`not_MP_13_P_36` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000036`).  Degenerate, exactly as `MP_9_P_36`/`MP_10_P_36`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_36 : MP_11 P_36 :=
  MP_11_of_forall_isMulCommutative P_36 P_36_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000036`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_36 : MP_15 P_36 :=
  MP_15_of_forall_isMulCommutative P_36 P_36_of_isMulCommutative

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000036`).

Symmetry, `a * b * c = 0 → a * c * b = 0`, is a purely universal elementwise implication, so it
transports coordinatewise through a product over an arbitrary index type; no witness is chosen and
no finiteness is used. -/
@[dart_metaproperty]
theorem MP_6_P_36 : MP_6.{u} P_36 := by
  dsimp [MP_6, P_36, RingProperty.left]
  intro ι _ R _ h a b c habc
  funext i
  simpa using h i (a i) (b i) (c i) (by simpa using congrFun habc i)

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000036`) —
immediate from the stronger `MP_6_P_36`. -/
@[dart_metaproperty]
theorem MP_5_P_36 : MP_5.{u} P_36 := MP_5_of_MP_6 MP_6_P_36


end DartLean
