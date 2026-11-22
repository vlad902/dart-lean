module

public import DartLean.Slop.RingProperties.P_30.Def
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_100004.Def

@[expose] public section

/-! # Hand-written refutations for `P_30` -/

namespace DartLean

/-- DaRT-unrecorded: `PROP_000030` (top simple Artinian) does not satisfy `METAPROP_000009`
(localization).  Same witness as `not_MP_9_P_29`: `R_100004 ≅ k⟦x, y⟧/(xy)` is local, hence
`P_30` (`T_95`); its localization `k((x)) × k((x))` would be top simple (`T_205`), hence local
(`T_238`, commutative), contradicting its nontrivial idempotent. -/
@[dart_metaproperty]
theorem not_MP_9_P_30.{u} : ¬ MP_9.{u} P_30 := by
  intro h
  obtain ⟨S, hnt, e, hidem, he0, he1⟩ := R_100004.localization_nontrivial_idempotent.{u}
  have hT : P_30 (Localization S) := h S (T_95 (inferInstance : IsLocalRing R_100004.{u}))
  have : IsLocalRing (Localization S) := 
    T_238 ⟨(inferInstance : IsMulCommutative (Localization S)), T_205 hT⟩
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1
  · exact he0 h0
  · exact he1 h1

section

universe u

theorem P_30_qWitness : P_30 QWitness.{u} := by dsimp [P_30]; exact ⟨QWitness.quotient_jacobson_isSimpleRing, QWitness.quotient_jacobson_isArtinianRing⟩

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000030`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `R ⧸ J(R)` is simple, which forces `R ⧸ J(R)` — hence `R` — to be nontrivial, so the zero
ring fails `P_30` and `MP_7 P_30` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_30 : ¬ MP_7 P_30 := by
  refine not_MP_7_of_fails_on_subsingleton (P := P_30) ?_ P_30_qWitness
  intro R _ hs h
  exact (not_subsingleton_iff_nontrivial.2 (@IsSimpleRing.instNontrivial _ _ h.1))
    (subsingleton_quotient_jacobson hs)

/-! ### `MP_11` (locality) is **FALSE** for `P_30` -/

/-- **Being simple Artinian modulo the radical is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000030`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A Boolean ring is semiprimitive (`jacobson_eq_bot_of_boolean`: `x ∈ J` gives `1 - x` a unit and
`(1 - x) * x = x - x² = 0`), so `BooleanWitness ⧸ J ≅ BooleanWitness`
(`booleanWitnessQuotJacobsonEquiv`) and the quotient inherits every failure of the ring itself.  A field satisfies both conjuncts;
`BooleanWitness ⧸ J ≅ BooleanWitness` fails the Artinian one.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_30 : ¬ MP_11 P_30 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨isSimpleRing_quot_jacobson_of_isField K hK, inferInstance⟩
  · exact fun h => not_isArtinianRing_quot_jacobson_booleanWitness h.2

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_30` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000030`).

`P_30` is `P_29` (top simple) plus `P_24` (`R ⧸ J(R)` Artinian), and it is the *first* conjunct
that fails: exactly as in `not_MP_5_P_29`, the coordinate idempotent `(1, 0)` of a two-fold
product survives modulo `J`, so `R ⧸ J(R)` is not simple.  The Artinian conjunct is perfectly
product-stable in the finite case, so nothing is gained by weakening it.  Witness:
`PiPairWitness = ℚ × ℚ`. -/
@[dart_metaproperty]
theorem not_MP_5_P_30 : ¬ MP_5.{u} P_30 :=
  not_MP_5_of_qWitness_pair P_30_qWitness
    fun h => not_isSimpleRing_quotient_jacobson_piPairWitness h.1

end

end DartLean
