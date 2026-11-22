module

public import DartLean.Slop.RingProperties.P_114.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_77.Properties
public import DartLean.Slop.Rings.R_132.SamuelPowerSeries
public import Mathlib.RingTheory.DedekindDomain.PID
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000114` (UFD) is not stable under finite (`MP_5`) or arbitrary (`MP_6`)
products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product
of fields: each factor is a UFD but the product has zero divisors. `QWitness × QWitness`
(`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_114.{u} : ¬ MP_5.{u} P_114 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_114)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_114_qWitness

universe u

/-- Every localization of a Dedekind domain at a prime is a UFD: it is a local Dedekind domain,
hence a PID (`IsPrincipalIdealRing.of_finite_maximals`). -/
theorem P_114_localization_atPrime_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (𝔭 : Ideal R) [𝔭.IsPrime] : P_114.left (Localization.AtPrime 𝔭) := by
  have : IsDedekindDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDedekindDomain R 𝔭.primeCompl_le_nonZeroDivisors _
  have : IsPrincipalIdealRing (Localization.AtPrime 𝔭) :=
    IsPrincipalIdealRing.of_finite_maximals
      ((Set.finite_singleton (IsLocalRing.maximalIdeal _)).subset
        fun _ hI => IsLocalRing.eq_maximalIdeal hI)
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, inferInstance⟩

/-- DaRT: `PROP_000114` (UFD) does not satisfy `METAPROP_000011` (local property), witnessed by
`RING_000077 = ℤ[√-5]`: a Dedekind domain (`P_111_R_77`), so every localization at a prime is a
local PID hence a UFD, yet `ℤ[√-5]` is not a UFD (`not_P_114_R_77`). -/
@[dart_metaproperty]
theorem not_MP_11_P_114 : ¬ MP_11.{u} P_114 := by
  intro h
  have : IsDedekindDomain R_77 := P_111_R_77.2
  have : IsDedekindDomain (ULift.{u} R_77) :=
    IsDedekindDomain.of_bijective (ULift.ringEquiv.symm : R_77 ≃+* ULift.{u} R_77).toRingHom
      (ULift.ringEquiv.symm : R_77 ≃+* ULift.{u} R_77).bijective
  exact not_P_114_R_77 (P_114.ulift_iff.mp
    (h fun 𝔭 _ => P_114_localization_atPrime_of_isDedekindDomain 𝔭))

/-- **Samuel**: `R_132⟦t⟧` is not a UFD. P. Samuel, *On unique factorization domains*,
Illinois J. Math. 5 (1961) 1–17, Theorem 4.1 (DaRT `CITE_000501`), with `a = x`, `b = z`,
`c = y`: `R_132.Samuel.not_uniqueFactorizationMonoid_powerSeries`. -/
theorem not_P_114_powerSeries_R_132 (prm : R_132.Param.{u}) :
    ¬ P_114.left (PowerSeries (R_132 prm)) := by
  rintro ⟨_, _, hufm⟩
  exact R_132.Samuel.not_uniqueFactorizationMonoid_powerSeries prm hufm

/-- DaRT: `PROP_000114` (UFD) does not satisfy `METAPROP_000014` (power series), witnessed by
`RING_000132` (Samuel's UFD, citation 501): a UFD (`P_114_R_132`) whose power series ring is not
(`not_P_114_powerSeries_R_132`). `R_132` is already universe-polymorphic. -/
@[dart_metaproperty]
theorem not_MP_14_P_114 : ¬ MP_14.{u} P_114 := fun h =>
  let ⟨prm⟩ := R_132.Param.nonempty.{u}
  not_P_114_powerSeries_R_132 prm (h (P_114_R_132 prm))

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000114`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct, so the zero
ring fails `P_114` and `MP_7 P_114` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_114 : ¬ MP_7 P_114 :=
  not_MP_7_of_requires_nontrivial (P := P_114)
    (fun h => haveI := h.2.1; inferInstance) P_114_qWitness

end DartLean
