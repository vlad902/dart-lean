module

public import DartLean.Slop.RingProperties.P_3.Meta
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000003` (simple ring) is not stable under finite (`MP_5`) or arbitrary (`MP_6`)
products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product of
fields: each factor is simple but the product has a nontrivial (central) idempotent, hence a
nonzero proper two-sided ideal. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument,
universe-polymorphically (`not_isSimpleRing_piPairWitness`). -/
@[dart_metaproperty]
theorem not_MP_5_P_3.{u} : ¬ MP_5.{u} P_3 :=
  not_MP_5_of_qWitness_pair P_3_qWitness not_isSimpleRing_piPairWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000003`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here a simple ring is nontrivial (`IsSimpleRing.instNontrivial`); the witness is any field, so the zero
ring fails `P_3` and `MP_7 P_3` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_3 : ¬ MP_7 P_3 :=
  not_MP_7_of_requires_nontrivial (P := P_3)
    (fun {R} _ h => haveI : IsSimpleRing R := h; inferInstance) P_3_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_3` -/

/-- **Simplicity is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000003`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is simple, but a *commutative*
simple ring is a field (`isSimpleRing_iff_isField`) and `BooleanWitness` is not even a domain
(`not_isSimpleRing_booleanWitness`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_3 : ¬ MP_11 P_3 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ not_isSimpleRing_booleanWitness
  intro K _ hK
  let _ : Field K := hK.toField
  exact (inferInstance : IsSimpleRing K)

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

end DartLean
