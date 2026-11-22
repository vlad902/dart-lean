module

public import DartLean.Slop.RingProperties.P_65.Meta
public import DartLean.Slop.Rings.R_100182.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000065` (PID) is not stable under finite (`MP_5`) or arbitrary (`MP_6`)
products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product
of fields: each factor is a PID but the product has zero divisors. `QWitness × QWitness`
(`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_65.{u} : ¬ MP_5.{u} P_65 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_65) (fun h => h.1) QWitness.{u} P_65_qWitness

/-- DaRT-unrecorded: **the centre of a principal ideal domain need not be one** (`MP_10`).
Witness: Cohn's skew Laurent series ring `R' = A((x; σ))`, `A = ℂ[T, T⁻¹]`, `σ` = conjugation
composed with `T ↦ T⁻¹` (`DartLean/Slop/Rings/R_100182/Def.lean`; Cohn, *Free Ideal Rings and
Localization in General Rings*, CUP 2006, Prop. 6.3.3/Thm. 6.3.7): `R'` is a left PID, while
`Z(R')` is not even Bézout. -/
@[dart_metaproperty]
theorem not_MP_10_P_65.{u} : ¬ MP_10.{u} P_65 := fun h =>
  R_100182.not_P_65_left_center <| P_65.ulift_iff.mp <| P_65.well_defined
    ((Subring.centerCongr (ULift.ringEquiv (R := R_100182.R'))).trans
      (ULift.ringEquiv (R := Subring.center R_100182.R')).symm)
    (h (P_65.ulift_iff.mpr R_100182.P_65_left_R'))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000065`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct forces `Nontrivial`, so the zero
ring fails `P_65` and `MP_7 P_65` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_65 : ¬ MP_7 P_65 :=
  not_MP_7_of_requires_nontrivial (P := P_65)
    (fun h => haveI := h.1; inferInstance) P_65_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_65` -/

/-- **Being a PID is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000065`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a PID, while `BooleanWitness`
is not even a domain (`not_isDomain_booleanWitness`: `e₀ * e₁ = 0` for the coordinate
idempotents).  Note this is a *nontrivial* refutation — the degenerate
`not_MP_11_of_isDomain` route (the zero ring has no primes) also applies, but says much less.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_65 : ¬ MP_11 P_65 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨inferInstance, inferInstance⟩
  · exact fun h => not_isDomain_booleanWitness h.1

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000065`).  **`MP_14 P_65` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  `k⟦t⟧` is a PID; `k⟦t⟧⟦X⟧` is not, since `(t, X)` is not
principal. -/
@[dart_metaproperty]
theorem not_MP_14_P_65 : ¬ MP_14.{u} P_65 := by
  intro h
  have hW : P_65.left PSDvrWitness.{u} := ⟨inferInstance, inferInstance⟩
  have hS := (h (R := PSDvrWitness.{u}) hW).2
  exact not_isPrincipal_psBadIdeal (hS.principal psBadIdeal)

end

end DartLean
