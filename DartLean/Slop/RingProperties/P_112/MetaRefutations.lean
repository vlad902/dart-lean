module

public import DartLean.Slop.RingProperties.P_112.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000112` (Hermite ring / domain with f.g. ideals projective) is not stable under
finite (`MP_5`) or arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n`
squarefree, not prime) `≅` a finite product of fields: each factor satisfies the property but
the product has zero divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument,
universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_112.{u} : ¬ MP_5.{u} P_112 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_112)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_112_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000112`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_112` and `MP_7 P_112` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_112 : ¬ MP_7 P_112 :=
  not_MP_7_of_requires_nontrivial (P := P_112)
    (fun h => haveI := h.2.1; inferInstance) P_112_qWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000112`).

**`MP_14 P_112` is false**, with the witness `PSDvrWitness = (ULift ℚ)⟦t⟧`: a DVR is a PID,
so every ideal is free (`free_ideal_of_isPrincipalIdealRing`) and in particular projective, i.e.
`PSDvrWitness` is a Prüfer domain.  Its power series ring `k⟦t, X⟧` is a two-dimensional regular
local ring, and the finitely generated ideal `(t, X)` (`psBadIdeal`) is not projective there
(`not_projective_psBadIdeal`): `k⟦t, X⟧` is local (`isLocalRing_powerSeries`), so a finitely
generated projective module over it is free, and a free ideal of a commutative domain is principal
(`isPrincipal_of_free_ideal`) — contradicting `not_isPrincipal_psBadIdeal`.

**A field is not a witness** — `k⟦X⟧` is a DVR, hence Prüfer.  This is the same "dimension jumps
by one" failure as `P_111` (Dedekind), `P_113` (Euclidean) and the whole
principal/Bézout/hereditary family; a rank-2 valuation domain (Ohm 1966) refutes it too, via
"Prüfer ⟹ integrally closed", but the DVR witness is far cheaper. -/

/-- **Power series rings — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_14_P_112 : ¬ MP_14.{u} P_112 := by
  intro h
  have hW : P_112.left PSDvrWitness.{u} :=
    ⟨inferInstance, inferInstance, fun I _ => projective_ideal_of_isPrincipalIdealRing I⟩
  obtain ⟨_, _, hproj⟩ := h (R := PSDvrWitness.{u}) hW
  exact not_projective_psBadIdeal (hproj psBadIdeal psBadIdeal_fg)

end

section

universe u

open Polynomial in
end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_112`.**  DART-unrecorded.  Every stalk of `∏_ℕ 𝔽₂` is a
field, hence a Prüfer domain, but `∏_ℕ 𝔽₂` is not a domain (`not_isDomain_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_112 : ¬ MP_11.{u} P_112 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, fun I _ => inferInstance⟩)
    (fun h => by
      obtain ⟨hcomm, hdom, -⟩ := h
      exact not_isDomain_booleanWitness hdom)

end

end DartLean
