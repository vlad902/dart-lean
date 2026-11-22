module

public import DartLean.Slop.RingProperties.P_127.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.Valuation.ValuationPowerSeriesNotNormal
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.RingTheorems.T_307
public import DartLean.Slop.RingTheorems.T_319
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000127` (integrally closed domain) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor is an integrally closed domain but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_127.{u} : ¬ MP_5.{u} P_127 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_127)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_127_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000127`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_127` and `MP_7 P_127` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_127 : ¬ MP_7 P_127 :=
  not_MP_7_of_requires_nontrivial (P := P_127)
    (fun h => haveI := h.2.1; inferInstance) P_127_qWitness

end

/-- **Power series rings — REFUTED.**  DART-unrecorded.  `R_100099.V` (a rank-`ω` valuation
domain) is an integrally closed domain, but `V⟦X⟧` is not integrally closed (Ohm, Trans. Amer.
Math. Soc. 122 (1966), Thm. 0.1, constructively as `R_100099.not_isIntegrallyClosed`); see
`DartLean/Slop/Valuation/ValuationPowerSeriesNotNormal.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_127.{u} : ¬ MP_14.{u} P_127 := fun h =>
  ValuationPowerSeriesNotNormal.not_P_127_powerSeries_colexHahnV.{u}
    (h (T_319 (T_307 ValuationPowerSeriesNotNormal.P_123_colexHahnV.{u})))

/-- `P_127` (normal domain) forces the ring to be a domain. -/
theorem isDomain_of_P_127 {R : Type*} [Ring R] (h : P_127.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_127` (normal domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_127` (`P_127_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_127.{u} : ¬ MP_11.{u} P_127 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_127 h) P_127_of_field

end DartLean
