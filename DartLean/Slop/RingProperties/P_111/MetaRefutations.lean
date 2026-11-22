module

public import DartLean.Slop.RingProperties.P_111.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000111` (Dedekind domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a Dedekind domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically:
`IsDedekindDomain` extends `IsDomain`. -/
@[dart_metaproperty]
theorem not_MP_5_P_111.{u} : ¬ MP_5.{u} P_111 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_111)
    (fun h => by
      obtain ⟨hcomm, hdd⟩ := h
      let := @IsMulCommutative.instCommRing _ _ hcomm
      exact hdd.toIsDomain)
    QWitness.{u} P_111_qWitness

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000111`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsDedekindDomain` extends `IsDomain`, so the zero
ring fails `P_111` and `MP_7 P_111` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_111 : ¬ MP_7 P_111 :=
  not_MP_7_of_requires_nontrivial (P := P_111)
    (fun h => haveI := h.2; inferInstance) P_111_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_111` -/

/-- **Being a Dedekind domain is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000111`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a Dedekind domain
(dimension `≤ 1`, Noetherian, integrally closed), but `BooleanWitness` is not Noetherian
(`not_isNoetherianRing_booleanWitness`) and not a domain.  The "locally a DVR or a field"
characterisation of Dedekind domains *presupposes* Noetherianness; `MP_11` supplies none.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_111 : ¬ MP_11 P_111 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, hd⟩
    exact not_isNoetherianRing_booleanWitness inferInstance

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000111`).

**`MP_14 P_111` is false**, for the most classical reason there is: **the Krull dimension goes up
by one**, `dim R⟦X⟧ = dim R + 1` for Noetherian `R` (Matsumura, *Commutative Ring Theory*,
Thm. 15.4), while a Dedekind domain is by definition of dimension `≤ 1`.  Concretely, in `S⟦X⟧`
the ideal `(X)` is a nonzero prime (`PowerSeries.span_X_isPrime`) which is *not* maximal as soon
as `S` has a nonzero nonunit `a`, because `(X) ⊊ (C a, X) ⊊ S⟦X⟧`.

**A field is not a witness here** (the standing warning for this whole family):
`k⟦X⟧` is a DVR, hence a Dedekind domain, so the base ring must have Krull dimension `≥ 1`.  We
reuse the witness `PSDvrWitness = (ULift ℚ)⟦t⟧`, a DVR — hence a PID, hence a Dedekind
domain (`IsPrincipalIdealRing.isDedekindDomain`) — whose power series ring `k⟦t, X⟧` is a
two-dimensional regular local ring.

The same witness and the same failure refute `P_112` (Prüfer) and `P_113` (Euclidean) below;
see also `not_MP_14_P_15`/`not_MP_14_P_65`… for the principal/Bézout family. -/

/-- **`(C a, X)` is a proper ideal of `S⟦X⟧`** whenever `a` is a nonunit: applying
`constantCoeff` to `c * C a + d * X = 1` gives `constantCoeff c * a = 1`. -/
theorem span_pair_powerSeries_ne_top {S : Type u} [CommRing S] {a : S} (hau : ¬ IsUnit a) :
    Ideal.span {(PowerSeries.C a : PowerSeries S), (PowerSeries.X : PowerSeries S)} ≠ ⊤ := by
  intro htop
  have h1 : (1 : PowerSeries S) ∈
      Ideal.span {(PowerSeries.C a : PowerSeries S), (PowerSeries.X : PowerSeries S)} := by
    rw [htop]; trivial
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h1
  refine hau (IsUnit.of_mul_eq_one (PowerSeries.constantCoeff c) ?_)
  have h4 := congrArg PowerSeries.constantCoeff hcd
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero,
    add_zero, map_one] at h4
  rw [mul_comm]
  exact h4

/-- **`S⟦X⟧` never has dimension `≤ 1`** once `S` is a domain with a nonzero nonunit `a`: `(X)` is
a nonzero prime, and `(X) ≤ (C a, X) ≠ ⊤` with `C a ∉ (X)`, so `(X)` is not maximal. -/
theorem not_dimensionLEOne_powerSeries {S : Type u} [CommRing S] [IsDomain S] {a : S}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) : ¬ Ring.DimensionLEOne (PowerSeries S) := by
  intro hdim
  have hprime : (Ideal.span {(PowerSeries.X : PowerSeries S)}).IsPrime :=
    (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.prime_X
  have hne : (Ideal.span {(PowerSeries.X : PowerSeries S)}) ≠ ⊥ := by
    intro hbot
    have : (PowerSeries.X : PowerSeries S) ∈ (⊥ : Ideal (PowerSeries S)) := by
      rw [← hbot]; exact Ideal.subset_span rfl
    exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp this)
  have hmax : (Ideal.span {(PowerSeries.X : PowerSeries S)}).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hne hprime
  have hle : (Ideal.span {(PowerSeries.X : PowerSeries S)}) ≤
      Ideal.span {(PowerSeries.C a : PowerSeries S), (PowerSeries.X : PowerSeries S)} := by
    rw [Ideal.span_le]
    rintro x rfl
    exact Ideal.subset_span (by simp)
  have heq := hmax.eq_of_le (span_pair_powerSeries_ne_top hau) hle
  have hmem : (PowerSeries.C a : PowerSeries S) ∈
      Ideal.span {(PowerSeries.X : PowerSeries S)} := by
    rw [heq]; exact Ideal.subset_span (by simp)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  have := congrArg PowerSeries.constantCoeff hg
  simp only [map_mul, PowerSeries.constantCoeff_X, mul_zero, PowerSeries.constantCoeff_C] at this
  exact ha0 this.symm

/-- **Power series rings — REFUTED.**  `PSDvrWitness = (ULift ℚ)⟦t⟧` is a DVR, hence a PID, hence a
Dedekind domain; `PSDvrWitness⟦X⟧ = k⟦t, X⟧` has dimension `2`, so it is not. -/
@[dart_metaproperty]
theorem not_MP_14_P_111 : ¬ MP_14.{u} P_111 := by
  intro h
  have hW : P_111.left PSDvrWitness.{u} :=
    ⟨inferInstance, IsPrincipalIdealRing.isDedekindDomain _⟩
  obtain ⟨_, hS⟩ := h (R := PSDvrWitness.{u}) hW
  have : IsDedekindDomain (PowerSeries PSDvrWitness.{u}) := hS
  have hau : ¬ IsUnit (PowerSeries.X : PSDvrWitness.{u}) := by
    intro hu
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hu
    exact not_isUnit_zero hu
  exact not_dimensionLEOne_powerSeries (S := PSDvrWitness.{u}) PowerSeries.X_ne_zero hau
    inferInstance

end

section

universe u

open Polynomial in
end

end DartLean
