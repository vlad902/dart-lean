module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingTheorems.T_95
public import DartLean.Slop.RingTheorems.T_205
public import DartLean.Slop.RingTheorems.T_238
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiCentralIdempotent
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_100004.Def

@[expose] public section

/-! # Hand-written refutations for `P_29` -/

namespace DartLean

/-- DaRT-unrecorded: `PROP_000029` (top simple) does not satisfy `METAPROP_000009`
(localization).  `R_100004 ≅ k⟦x, y⟧/(xy)` is local, so `R ⧸ J(R)` is a field (`T_95`,
`T_205`); its localization `T = k((x)) × k((x))` at the powers of `(x, x)` is commutative, so
`P_29 T` would make it local (`T_238`), but it carries a nontrivial idempotent
(`R_100004.localization_nontrivial_idempotent`). -/
@[dart_metaproperty]
theorem not_MP_9_P_29.{u} : ¬ MP_9.{u} P_29 := by
  intro h
  obtain ⟨S, hnt, e, hidem, he0, he1⟩ := R_100004.localization_nontrivial_idempotent.{u}
  have hT : P_29 (Localization S) := 
    h S (T_205 (T_95 (inferInstance : IsLocalRing R_100004.{u})))
  have : IsLocalRing (Localization S) := 
    T_238 ⟨(inferInstance : IsMulCommutative (Localization S)), hT⟩
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1
  · exact he0 h0
  · exact he1 h1

section

universe u

theorem P_29_qWitness : P_29 QWitness.{u} := by dsimp [P_29]; exact QWitness.quotient_jacobson_isSimpleRing

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000029`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `R ⧸ J(R)` is simple, which forces `R ⧸ J(R)` — hence `R` — to be nontrivial, so the zero
ring fails `P_29` and `MP_7 P_29` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_29 : ¬ MP_7 P_29 := by
  refine not_MP_7_of_fails_on_subsingleton (P := P_29) ?_ P_29_qWitness
  intro R _ hs h
  exact (not_subsingleton_iff_nontrivial.2 (@IsSimpleRing.instNontrivial _ _ h))
    (subsingleton_quotient_jacobson hs)

/-! ### `MP_11` (locality) is **FALSE** for `P_29` -/

/-- **Being simple modulo the radical is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000029`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A Boolean ring is semiprimitive (`jacobson_eq_bot_of_boolean`: `x ∈ J` gives `1 - x` a unit and
`(1 - x) * x = x - x² = 0`), so `BooleanWitness ⧸ J ≅ BooleanWitness`
(`booleanWitnessQuotJacobsonEquiv`) and the quotient inherits every failure of the ring itself.  For a field `K ⧸ J(K) ≅ K` is simple
(`isSimpleRing_quot_jacobson_of_isField`), while `BooleanWitness ⧸ J ≅ BooleanWitness` is not
(`not_isSimpleRing_quot_jacobson_booleanWitness`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_29 : ¬ MP_11 P_29 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    not_isSimpleRing_quot_jacobson_booleanWitness
  intro K _ hK
  exact isSimpleRing_quot_jacobson_of_isField K hK

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_29` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000029`).

Passing to `R ⧸ J(R)` does *not* rescue simplicity here, because the Jacobson radical contains no
nonzero idempotent (`eq_zero_of_isIdempotentElem_of_mem_jacobson`): the coordinate idempotent
`e = (1, 0)` of a two-fold product therefore has an image mod `J` that is again a central
idempotent different from `0` and `1`, so `R ⧸ J(R)` is not simple either
(`not_isSimpleRing_quotient_jacobson_of_central_idempotent`,
`DartLean/Slop/Products/PiCentralIdempotent.lean`).  Witness: `PiPairWitness = ℚ × ℚ`, where in fact
`J = 0` and the quotient is `ℚ × ℚ` itself.

So the failure is not an artifact of the radical: no ring property of the shape
"`R ⧸ J(R)` is simple" can be product-stable. -/
@[dart_metaproperty]
theorem not_MP_5_P_29 : ¬ MP_5.{u} P_29 :=
  not_MP_5_of_qWitness_pair P_29_qWitness not_isSimpleRing_quotient_jacobson_piPairWitness

end

end DartLean
