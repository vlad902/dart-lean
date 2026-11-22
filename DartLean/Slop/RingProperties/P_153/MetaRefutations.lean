module

public import DartLean.Slop.RingProperties.P_153.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.FieldPolynomialPowerSeries
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000153` (almost Dedekind domain) is not stable under finite (`MP_5`) or
arbitrary (`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅`
a finite product of fields: each factor satisfies the property but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_153.{u} : ¬ MP_5.{u} P_153 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_153)
    (fun h => by obtain ⟨_, hdom, _⟩ := h; exact hdom) QWitness.{u} P_153_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000153`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_153` and `MP_7 P_153` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_153 : ¬ MP_7 P_153 :=
  not_MP_7_of_requires_nontrivial (P := P_153)
    (fun h => haveI := h.2.1; inferInstance) P_153_qWitness

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000153`).

**Witness: the DVR `PSDvrWitness = (ULift ℚ)⟦t⟧`** (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`).
A DVR is an almost Dedekind domain — it is a Dedekind domain, so every localization at a nonzero
prime is a DVR (`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`).

`S = PSDvrWitness⟦X⟧ = k⟦t, X⟧` is not: it is **local** (`isLocalRing_powerSeries`), so its only
maximal ideal is `𝔐 = (t, X)` and `Localization.AtPrime 𝔐 ≅ S` itself
(`IsLocalization.atUnits`, the localization at a submonoid of units).  Were that a DVR, `S` would
be a principal ideal ring — but `(C t, X)` is a finitely generated non-principal ideal of `S`
(`not_isPrincipal_psBadIdeal`, the power-series mirror of `(2, X) ⊆ ℤ[X]`).  And `S` is not a
field either (`powerSeries_not_isField`), so DART's first disjunct does not save it.

This is the dimension jump `dim R⟦X⟧ = dim R + 1` (Matsumura, *Commutative Ring Theory*, Thm 15.4)
in its sharpest form: almost Dedekind bounds the Krull dimension by `1`, and `k⟦t, X⟧` is
2-dimensional regular local.  Same reason, same witness, as `not_MP_14_P_111` (Dedekind),
`not_MP_14_P_112` (Prüfer) and `not_MP_14_P_113` (Euclidean).  A field is not a witness
(`k⟦X⟧` is a DVR); `MP_12` is DART-recorded false. -/

/-- **A DVR is an almost Dedekind domain.**  It is a Dedekind domain, and it is local, so its only
maximal ideal is `(t) ≠ ⊥`, whose localization is a DVR. -/
theorem P_153_psDvrWitness : P_153.left PSDvrWitness.{u} := by
  have hdd : IsDedekindDomain PSDvrWitness.{u} := IsPrincipalIdealRing.isDedekindDomain _
  refine ⟨inferInstance, inferInstance, Or.inr fun 𝔪 hm => ?_⟩
  have h𝔪 : 𝔪 = IsLocalRing.maximalIdeal PSDvrWitness.{u} := IsLocalRing.eq_maximalIdeal hm
  have hne : 𝔪 ≠ ⊥ := by
    rw [h𝔪]; exact IsDiscreteValuationRing.not_a_field PSDvrWitness.{u}
  have _ : 𝔪.IsPrime := hm.isPrime
  have _ : IsDomain (Localization.AtPrime 𝔪) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hne _

/-- **`k⟦t, X⟧` is not an almost Dedekind domain.**  It is local, its localization at its maximal
ideal is itself, and it is not a principal ideal ring. -/
theorem not_P_153_psDvrPowerSeries : ¬ P_153.left (PowerSeries PSDvrWitness.{u}) := by
  classical
  have hloc : IsLocalRing (PowerSeries PSDvrWitness.{u}) := isLocalRing_powerSeries _
  dsimp [P_153, RingProperty.left]
  rintro ⟨hc, hd, hfield | hdvr⟩
  · exact powerSeries_not_isField PSDvrWitness.{u} hfield
  · have hm : (IsLocalRing.maximalIdeal (PowerSeries PSDvrWitness.{u})).IsMaximal :=
      IsLocalRing.maximalIdeal.isMaximal _
    have hdvr' := hdvr _ hm
    have hunits : (IsLocalRing.maximalIdeal (PowerSeries PSDvrWitness.{u})).primeCompl ≤
        IsUnit.submonoid (PowerSeries PSDvrWitness.{u}) := fun x hx =>
      IsLocalRing.notMem_maximalIdeal.mp hx
    have e : PowerSeries PSDvrWitness.{u} ≃+*
        Localization.AtPrime (IsLocalRing.maximalIdeal (PowerSeries PSDvrWitness.{u})) :=
      (IsLocalization.atUnits _ _ hunits).toRingEquiv
    have _ : IsDiscreteValuationRing (PowerSeries PSDvrWitness.{u}) :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
    exact not_isPrincipal_psBadIdeal (IsPrincipalIdealRing.principal psBadIdeal.{u})

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_153 : ¬ MP_14.{u} P_153 := fun h =>
  not_P_153_psDvrPowerSeries (h P_153_psDvrWitness)

end

/-- **`MP_11` ("is local") is FALSE for `P_153`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_153` (`P_153_of_isField`), but `∏_ℕ 𝔽₂` is not a domain. -/
@[dart_metaproperty]
theorem not_MP_11_P_153.{u} : ¬ MP_11.{u} P_153 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_153_of_isField hK)
    fun ⟨_, hdom, _⟩ => not_isDomain_booleanWitness hdom

end DartLean
