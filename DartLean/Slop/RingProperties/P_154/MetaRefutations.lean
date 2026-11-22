module

public import DartLean.Slop.RingProperties.P_154.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000154` (uniserial domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a uniserial domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_154.{u} : ¬ MP_5.{u} P_154 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_154) (fun h => h.1) QWitness.{u} P_154_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000154`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct forces `Nontrivial`, so the zero
ring fails `P_154` and `MP_7 P_154` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_154 : ¬ MP_7 P_154 :=
  not_MP_7_of_requires_nontrivial (P := P_154)
    (fun h => haveI := h.1; inferInstance) P_154_qWitness

/-- **Power series rings — REFUTED.**  DART-unrecorded (`METAPROP_000014` has
no record for `PROP_000154`).

`P_154 = IsDomain ∧ P_76.left`, and the uniserial conjunct already fails: the witness is the DVR
`PSDvrWitness = (ULift ℚ)⟦t⟧`, a uniserial domain (`ValuationRing.le_total_ideal`) whose power
series ring `k⟦t, X⟧` has the incomparable pair of ideals `(C t)`, `(X)` — see `not_MP_14_P_76`
and `DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`.  Note the domain conjunct survives (`S⟦X⟧` is a
domain whenever `S` is), so the failure is purely in the chain condition. -/
@[dart_metaproperty]
theorem not_MP_14_P_154 : ¬ MP_14.{u} P_154 := fun h =>
  not_P_154_psDvrPowerSeries (h (R := PSDvrWitness.{u}) P_154_psDvrWitness)

end

/-- **`MP_11` ("is local") is FALSE for `P_154`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_154` (`P_154_of_isField`), but `∏_ℕ 𝔽₂` is not a domain. -/
@[dart_metaproperty]
theorem not_MP_11_P_154.{u} : ¬ MP_11.{u} P_154 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_154_of_isField hK)
    fun ⟨hdom, _⟩ => not_isDomain_booleanWitness hdom

end DartLean
