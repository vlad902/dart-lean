module

public import DartLean.Slop.RingProperties.P_124.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100178.Def
public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.Slop.Rings.R_100166.Def
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000124` (atomic domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is an atomic domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_124.{u} : ¬ MP_5.{u} P_124 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_124)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_124_qWitness

/-- `PROP_000124` (atomic domain) does not pass to localizations (`METAPROP_000009`).  Same witness
as `not_MP_9_P_88` (Coykendall–Gotti, arXiv:2406.02503, §6.1 Example 8): `𝔽₂[{0} ∪ ℚ_{≥1}]` is an
ACCP (hence atomic) domain whose localization at the monomials is a perfect non-field domain with
no irreducibles at all. -/
@[dart_metaproperty]
theorem not_MP_9_P_124.{u} : ¬ MP_9.{u} P_124 :=
  R_100178.localizationOf_T_R.not_MP_9 (P_124.ulift_iff.mpr R_100178.P_124_R)
    (fun h => R_100178.not_P_124_T (P_124.ulift_iff.mp h))

/-- **`PROP_000124` (atomic domain) does not pass to power series rings (`METAPROP_000014`).**
The atomic domain `A = 𝒜^∞(ℚ[x^{1/2^∞}])` (Roitman's atomic closure) has `A⟦X⟧` non-atomic:
`C (x - 1) + X` has no factorization into irreducibles.  See
`DartLean/Slop/Rings/R_100166/Def.lean`; the literature reference for the failure is
M. Roitman, *On the atomic property for power series rings*, J. Pure Appl. Algebra 145 (2000)
309–319 (a different construction). -/
@[dart_metaproperty]
theorem not_MP_14_P_124.{u} : ¬ MP_14.{u} P_124 := by
  have h2 : (2 : ULift.{u} ℚ) ≠ 0 := fun h ↦ by
    have := congrArg ULift.down h
    norm_num at this
  exact fun hP ↦ R_100166.not_P_124_powerSeries_A (ULift.{u} ℚ) h2
    (hP (R_100166.P_124_A (ULift.{u} ℚ)))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000124`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_124` and `MP_7 P_124` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_124 : ¬ MP_7 P_124 :=
  not_MP_7_of_requires_nontrivial (P := P_124)
    (fun h => haveI := h.2.1; inferInstance) P_124_qWitness

end

/-- `P_124` (atomic domain) forces the ring to be a domain. -/
theorem isDomain_of_P_124 {R : Type*} [Ring R] (h : P_124.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_124` (atomic domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_124` (`P_124_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_124.{u} : ¬ MP_11.{u} P_124 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_124 h) P_124_of_field

end DartLean
