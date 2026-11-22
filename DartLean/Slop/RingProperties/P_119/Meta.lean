module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.RingProperties.P_119.CompleteQ26Finite
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_119` ("analytically normal")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000119`; the declaration below is a *suggestion* for DART
rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000119`).

`PROP_000119` ("analytically normal") is `commutative_only: true` in DART, and this repo formalizes
it via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an
`IsMulCommutative R` witness inside `toPred`, so `P_119.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_119 : MP_10 P_119 := MP_10_of_isMulCommutative P_119 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000119`).

`PROP_000119` ("analytically normal") is `commutative_only: true` in DART, and this repo formalizes
it via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an
`IsMulCommutative R` witness inside `toPred`, so `P_119.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_119 : MP_8 P_119 := MP_8_of_isMulCommutative P_119 fun ⟨h, _⟩ ↦ h

/-! ### Power series (`MP_14`) — OPEN, reduced to a single question about completions -/

open PowerSeries IsLocalRing in
/-- **`MP_14` for `P_119`, reduced to its exact mathematical content.**

`MP_14 P_119` holds **iff** the `𝔪`-adic completion `R̂` of a local ring, when normal, stays normal
after adjoining a power-series variable.  All the `AdicCompletion`-of-`R⟦X⟧` bookkeeping is
discharged by the unconditional double-completion isomorphism
`AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv`
(`AdicCompletion 𝔫 R⟦X⟧ ≃+* R̂⟦X⟧`, `𝔫 = maximalIdeal R⟦X⟧`, no Noetherian/f.g. hypothesis), built
for `MP_14_P_120`.  The right-hand side is proved below (`MP_14_P_119`).

Being a completion is essential: the naive strengthening *"`A` local + `IsNormalRing A` ⟹
`IsNormalRing A⟦X⟧`"* is **false** — a valuation domain `V` of rank `≥ 2` is local and normal, yet
`V⟦X⟧` is not integrally closed (J. Ohm, *Some counterexamples related to integral closure in
`D[[x]]`*, Trans. Amer. Math. Soc. 122 (1966) 321–333, Theorem 0.1: `⋂ₙ aⁿV` is the next prime up
for `a` in the height-one prime). -/
theorem MP_14_P_119_iff :
    MP_14.{u} P_119.{u} ↔ ∀ (R : Type u) [CommRing R] [IsLocalRing R],
      IsNormalRing (AdicCompletion (maximalIdeal R) R) →
      IsNormalRing (AdicCompletion (maximalIdeal R) R)⟦X⟧ := by
  constructor
  · intro h₀ R _ _ hnorm
    have h : ∀ {R : Type u} [Ring R], P_119.left R → P_119.left R⟦X⟧ := h₀
    obtain ⟨hcPS, hlPS, hnormPS⟩ := h (R := R) ⟨inferInstance, ‹IsLocalRing R›, hnorm⟩
    rw [← AdicCompletionPowerSeries.nId_eq_maximalIdeal] at hnormPS
    exact DartLean.IsNormalRing.of_ringEquiv'
      (AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv R) hnormPS
  · intro h
    change ∀ {R : Type u} [Ring R], P_119.left R → P_119.left R⟦X⟧
    intro R _ hP
    obtain ⟨hcomm, hloc, hnorm⟩ := hP
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ : IsLocalRing R := hloc
    have hlocPS : IsLocalRing R⟦X⟧ := isLocalRing_powerSeries R
    refine ⟨inferInstance, hlocPS, ?_⟩
    rw [← AdicCompletionPowerSeries.nId_eq_maximalIdeal]
    exact DartLean.IsNormalRing.of_ringEquiv'
      (AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv R).symm (h R hnorm)

/-- **The power series ring.**  DART-unrecorded (`METAPROP_000014` has no record for
`PROP_000119`) — found and formalized.

`MP_14 P_119` is **true**: if `R̂` is normal then so is `R̂⟦X⟧` (`MP_14_P_119_iff`), and this holds
because `R̂` is a local integrally closed domain complete along `K_n = ker(R̂ → R ⧸ 𝔪ⁿ)`:

* `p1_of_isLocalFiltComplete` (`CompleteP1.lean`): such a domain satisfies condition
  (P₁) of D. F. Anderson, D. E. Dobbs, M. Roitman, *When is a power series ring n-root closed?*,
  J. Pure Appl. Algebra 114 (1997) 111–131 (`a ∈ A`, `b ∈ A*`, `ab ∈ A ⟹ ab² ∈ A`), via a
  topology-collapse argument in the ring of `c⁻¹`-bounded evaluations of `A[b]⟦T⟧` at `a`.
* `powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete` (`CompleteQ26.lean`,
  `CompleteQ26Finite.lean`): for such a domain every `t ∈ 𝔪`
  clears every coefficient of every element of `Frac A⟦X⟧` integral over `A⟦X⟧` — Vandermonde
  extraction over `N+1` evaluation points (an unramified extension `A[θ]` when the residue field is
  finite, `ResidueFieldEnlargement.lean`) and the `(I₂)` absorption of
  `mem_range_of_forall_eq_add_pow_mul`.  This answers ADR's Question 2.6 positively for complete
  local domains.
* ADR Thm 3.3 (constant denominators, `ConstantDenominator.lean`) and Ohm's Theorem 3.2
  (`OhmIntegral.lean`) turn this into `IsIntegrallyClosed A⟦X⟧`
  (`isIntegrallyClosed_powerSeries_of_isLocalFiltComplete'`), and
  `isNormalRing_powerSeries_adicCompletion` packages it for `R̂`. -/
@[dart_metaproperty]
theorem MP_14_P_119 : MP_14.{u} P_119.{u} :=
  MP_14_P_119_iff.mpr fun R _ _ hnorm ↦ isNormalRing_powerSeries_adicCompletion R hnorm

end DartLean
