module

public import DartLean.Slop.RingProperties.P_126.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.RingProperties.P_126.Def
public import DartLean.Slop.Valuation.ValuationPowerSeriesNotNormal
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.RingTheorems.T_319
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import DartLean.Slop.RingTheorems.T_307
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000126` (pre-Schreier / primal domain) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor satisfies the property but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically:
`P_126.left A` forces `P_127.left A` (integrally closed domain), which forces `IsDomain A`. -/
@[dart_metaproperty]
theorem not_MP_5_P_126.{u} : ¬ MP_5.{u} P_126 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_126)
    (fun h => by obtain ⟨_, hp127, _⟩ := h; obtain ⟨_, hdomA, _⟩ := hp127; exact hdomA)
    QWitness.{u} P_126_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000126`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct inside `P_127`, so the zero
ring fails `P_126` and `MP_7 P_126` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_126 : ¬ MP_7 P_126 :=
  not_MP_7_of_requires_nontrivial (P := P_126)
    (fun h => haveI := h.2.1.2.1; inferInstance) P_126_qWitness

end

/-- **Power series rings — REFUTED.**  DART-unrecorded.  `R_100099.V` (a rank-`ω` valuation
domain) is a GCD domain, hence Schreier (`T_307`), but `V⟦X⟧` is not integrally closed (Ohm,
Trans. Amer. Math. Soc. 122 (1966), Thm. 0.1), so not Schreier (`T_319`); see
`DartLean/Slop/Valuation/ValuationPowerSeriesNotNormal.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_126.{u} : ¬ MP_14.{u} P_126 := fun h =>
  ValuationPowerSeriesNotNormal.not_P_127_powerSeries_colexHahnV.{u}
    (T_319 (h (T_307 ValuationPowerSeriesNotNormal.P_123_colexHahnV.{u})))

/-- `P_126` (Schreier domain) forces the ring to be a domain. -/
theorem isDomain_of_P_126 {R : Type*} [Ring R] (h : P_126.left R) : IsDomain R := by
  obtain ⟨_, ⟨_, hd, _⟩, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_126` (Schreier domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_126` (`P_126_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_126.{u} : ¬ MP_11.{u} P_126 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_126 h) P_126_of_field

end DartLean
