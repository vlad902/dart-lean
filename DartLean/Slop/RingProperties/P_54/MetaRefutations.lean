module

public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- `QWitness = ULift ℚ` is a field. -/
theorem P_54_qWitness.{u} : P_54 QWitness.{u} := Field.toIsField _

/-- DaRT: `PROP_000054` (field) is not stable under finite products (`METAPROP_000005`),
witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product of fields:
each factor is a field but the product has zero divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the
same argument, universe-polymorphically: a field is a domain (`IsField.isDomain`), and
`PiDomainObstruction.not_MP_5_of_isDomain` kills every domain-implying property at the
coordinate idempotent of a two-fold product. DaRT does not record `METAPROP_000006` for
`PROP_000054` (only `MP_5`). -/
@[dart_metaproperty]
theorem not_MP_5_P_54.{u} : ¬ MP_5.{u} P_54 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_54) (fun h => h.isDomain)
    QWitness.{u} P_54_qWitness

/-- **Arbitrary (not necessarily full) corners — REFUTED.** `MP_7` places no restriction on
the idempotent, so `e = 0` is legal, and `0·R·0` is the zero ring
(`subsingleton_corner_zero`); `IsField` forces `Nontrivial`, so the zero ring fails `P_54`
while `QWitness` satisfies it, refuting `MP_7 P_54` outright (`not_MP_7_of_isField`). -/
@[dart_metaproperty]
theorem not_MP_7_P_54.{u} : ¬ MP_7.{u} P_54 :=
  not_MP_7_of_isField (P := P_54) (fun h => h) P_54_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_54` -/

/-- **Being a field is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000054`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Trivially every field is a field, and
`BooleanWitness` is not one (`not_isField_booleanWitness`: it has zero divisors).  This is the
headline instance — "all stalks are fields" is *exactly* the statement that the ring is reduced of
Krull dimension `0` (von Neumann regular), which is strictly weaker than being a field.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_54 : ¬ MP_11 P_54 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ not_isField_booleanWitness
  intro K _ hK
  exact hK

end DartLean
