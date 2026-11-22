module

public import DartLean.Slop.RingProperties.P_122.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Rings.R_100231.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000122` (Mori domain) is not stable under finite (`MP_5`) or arbitrary (`MP_6`)
products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product
of fields: each factor is a Mori domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_122.{u} : ¬ MP_5.{u} P_122 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_122)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_122_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000122`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_122` and `MP_7 P_122` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_122 : ¬ MP_7 P_122 :=
  not_MP_7_of_requires_nontrivial (P := P_122)
    (fun h => haveI := h.2.1; inferInstance) P_122_qWitness

end

/-- `P_122` (Mori domain) forces the ring to be a domain. -/
theorem isDomain_of_P_122 {R : Type*} [Ring R] (h : P_122.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_122` (Mori domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_122` (`P_122_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_122.{u} : ¬ MP_11.{u} P_122 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_122 h) P_122_of_field

/-- **Mori domains are not stable under polynomial extension** (`MP_12`, FALSE).  Witness:
Roitman's Mori domain `A` over `𝔽₂` (M. Roitman, *On polynomial extensions of Mori domains over
countable fields*, J. Pure Appl. Algebra **64** (1990) 315–328, Prop. 7.3, via the lifting
theorem of M. Roitman, *On Mori domains and commutative rings with CC¹ II*, J. Pure Appl. Algebra
**61** (1989) 53–77, §§1–2), `R_100231.P_122_A`; `A[X]/(Z)` fails `CC¹`
(`R_100231.not_P_122_polynomial`). -/
@[dart_metaproperty]
theorem not_MP_12_P_122.{u} : ¬ MP_12.{u} P_122 :=
  PolynomialRingOf.not_MP_12 (A := Polynomial (R_100231.A R_100231.D))
    (B := R_100231.A R_100231.D) ⟨RingEquiv.refl _⟩
    (P_122.ulift_iff.mpr R_100231.P_122_A)
    (fun h => R_100231.not_P_122_polynomial (P_122.ulift_iff.mp h))

/-- **Mori domains are not stable under power series extension** (`MP_14`, FALSE), with the same
witness as `not_MP_12_P_122`: the polynomials `F_n, G_m` breaking `CC¹` for `A[X]/(Z)` do so in
`A⟦X⟧/(Z)` too (`R_100231.not_P_122_powerSeries`). -/
@[dart_metaproperty]
theorem not_MP_14_P_122.{u} : ¬ MP_14.{u} P_122 :=
  PowerSeriesOf.not_MP_14 (A := PowerSeries (R_100231.A R_100231.D))
    (B := R_100231.A R_100231.D) ⟨RingEquiv.refl _⟩
    (P_122.ulift_iff.mpr R_100231.P_122_A)
    (fun h => R_100231.not_P_122_powerSeries (P_122.ulift_iff.mp h))

end DartLean
