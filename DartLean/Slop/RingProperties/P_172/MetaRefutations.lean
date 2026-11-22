module

public import DartLean.Slop.RingProperties.P_172.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000172` (valuation ring, domain version) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor is a valuation domain but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_172.{u} : ¬ MP_5.{u} P_172 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_172)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.2) QWitness.{u} P_172_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000172`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_172` and `MP_7 P_172` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_172 : ¬ MP_7 P_172 :=
  not_MP_7_of_requires_nontrivial (P := P_172)
    (fun h => haveI := h.2.2; inferInstance) P_172_qWitness

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000172`).

`PROP_000172` ("valuation domain") is `PROP_000173 ∧ IsDomain`, and the refutation is the
`PROP_000173` one verbatim: the **DVR** `PSDvrWitness = (ULift ℚ)⟦t⟧` is a valuation domain, but
in `k⟦t, X⟧` the elements `t` and `X` are incomparable for divisibility (`t = X·f` kills the
constant coefficient, `X = t·f` makes `t` a unit), so `PSDvrWitness⟦X⟧` — although still a domain,
and even a 2-dimensional *regular local* one — is not a valuation ring.  See
`not_P_173_psDvrPowerSeries` (`P_173/MetaRefutations.lean`) and `not_P_76_psDvrPowerSeries`
(`DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`).

A field is not a witness here (`k⟦X⟧` is a DVR); the base ring must have Krull dimension `≥ 1`,
the rule for this whole family. -/

/-- A DVR is a valuation **domain**. -/
theorem P_172_psDvrWitness : P_172.left PSDvrWitness.{u} := by
  dsimp [P_172, P_173, RingProperty.left]
  exact ⟨inferInstance, ⟨inferInstance, PreValuationRing.iff_ideal_total.mpr ⟨P_76_psDvrWitness⟩⟩,
    inferInstance⟩

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_172 : ¬ MP_14.{u} P_172 := by
  intro h
  have hS := h P_172_psDvrWitness
  have hval : PreValuationRing (PowerSeries PSDvrWitness.{u}) := hS.2.1.2
  exact not_P_76_psDvrPowerSeries fun I J => (PreValuationRing.iff_ideal_total.mp hval).total I J

end

/-- **`MP_11` ("is local") is FALSE for `P_172`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_172` (`P_172_of_isField`), but `∏_ℕ 𝔽₂` is not a domain. -/
@[dart_metaproperty]
theorem not_MP_11_P_172.{u} : ¬ MP_11.{u} P_172 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_172_of_isField hK)
    fun h => by obtain ⟨_, hdom⟩ := T_524.mpr h; exact not_isDomain_booleanWitness hdom

end DartLean
