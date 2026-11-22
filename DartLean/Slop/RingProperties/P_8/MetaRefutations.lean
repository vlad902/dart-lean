module

public import DartLean.Slop.RingProperties.P_8.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000008` (domain) is not stable under finite (`METAPROP_000005`) or arbitrary
(`METAPROP_000006`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime)
`≅` a finite product of fields: each factor is a domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_8.{u} : ¬ MP_5.{u} P_8 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_8) (fun h => h) QWitness.{u} P_8_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000008`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsDomain` extends `Nontrivial`, so the zero
ring fails `P_8` and `MP_7 P_8` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_8 : ¬ MP_7 P_8 :=
  not_MP_7_of_requires_nontrivial (P := P_8)
    (fun {R} _ h => haveI : IsDomain R := h; inferInstance) P_8_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_8` -/

/-- **Being a domain is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000008`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a domain, but
`BooleanWitness` is not (`not_isDomain_booleanWitness`).  The correct local statement is
"`R` is reduced" (`MP_11_P_10`, true) — being a domain additionally requires `Spec R` to be
irreducible, a *global* connectivity condition that stalks cannot see.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_8 : ¬ MP_11 P_8 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ not_isDomain_booleanWitness
  intro K _ hK
  let _ : Field K := hK.toField
  exact (inferInstance : IsDomain K)

end

/-! ### `MP_13` (adic completion) is **FALSE** for `P_8` -/

end DartLean
