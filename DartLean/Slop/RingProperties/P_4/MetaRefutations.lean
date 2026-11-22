module

public import DartLean.RingProperties.P_4.Def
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

@[expose] public section

/-! # Metaproperty refutations for `P_4`

Hand-written `not_MP_<k>_P_4` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

theorem P_4_qWitness : P_4 QWitness.{u} := by dsimp [P_4]; exact ⟨inferInstance, inferInstance⟩

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000004`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsSimpleRing` forces `Nontrivial`; the witness is any field, so the zero
ring fails `P_4` and `MP_7 P_4` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_4 : ¬ MP_7 P_4 :=
  not_MP_7_of_requires_nontrivial (P := P_4)
    (fun h => haveI := h.1; inferInstance) P_4_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_4` -/

/-- **Being simple Artinian is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000004`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is simple and Artinian, but
`BooleanWitness` is neither (`not_isArtinianRing_booleanWitness` kills the second conjunct
outright).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_4 : ¬ MP_11 P_4 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨inferInstance, inferInstance⟩
  · exact fun h => not_isArtinianRing_booleanWitness h.2

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_4` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000004`).

A simple ring has no two-sided ideal other than `0` and itself, but a product of two nontrivial
rings always has one: the coordinate idempotent `e = (1, 0)` is central, idempotent and neither
`0` nor `1`, so `Re` is a proper nonzero two-sided ideal
(`not_isSimpleRing_of_central_idempotent`, `DartLean/Slop/Products/PiCentralIdempotent.lean`).  The witness
is `PiPairWitness = ℚ × ℚ`, whose factors are fields and hence simple Artinian.

The Artinian half of `P_4` is *not* what fails — a finite product of Artinian rings is Artinian —
so this is genuinely a failure of simplicity, and no weakening of `P_4` in that direction
recovers it. -/
@[dart_metaproperty]
theorem not_MP_5_P_4 : ¬ MP_5.{u} P_4 :=
  not_MP_5_of_qWitness_pair P_4_qWitness fun h => not_isSimpleRing_piPairWitness h.1

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

end DartLean
