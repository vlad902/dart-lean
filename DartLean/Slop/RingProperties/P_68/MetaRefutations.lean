module

public import DartLean.Slop.RingProperties.P_68.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Rings.R_100184.Def
public import DartLean.RingProperties.P_68.Def
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000068` (Bezout domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a Bezout domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_68.{u} : ¬ MP_5.{u} P_68 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_68) (fun h => h.1) QWitness.{u} P_68_qWitness

/-- DaRT-unrecorded: **the centre of a Bézout domain need not be Bézout** (`MP_10`).  Witness:
Cohn's `R = A + x K[[x; σ]]` with `A = ℂ[T, T⁻¹]`, `σ` = conjugation composed with `T ↦ T⁻¹`
(`DartLean/Slop/Rings/R_100184/Def.lean`; Cohn, *Free Ideal Rings and Localization in General
Rings*, CUP 2006, Prop. 6.3.1/Thm. 6.3.7): `R` is a left Bézout domain, while `Z(R)` maps onto
`A^σ ≅ ℝ[x, y]/(x² + y² − 1)` and `(x − 1, y)` has no generator there. -/
@[dart_metaproperty]
theorem not_MP_10_P_68.{u} : ¬ MP_10.{u} P_68 := fun h =>
  R_100184.not_P_68_left_center
    (P_68.ulift_iff.mp <| P_68.well_defined
      ((Subring.centerCongr (ULift.ringEquiv (R := R_100184.R))).trans
        (ULift.ringEquiv (R := Subring.center R_100184.R)).symm)
      (h (P_68.ulift_iff.mpr R_100184.P_68_left_R)))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000068`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct forces `Nontrivial`, so the zero
ring fails `P_68` and `MP_7 P_68` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_68 : ¬ MP_7 P_68 :=
  not_MP_7_of_requires_nontrivial (P := P_68)
    (fun h => haveI := h.1; inferInstance) P_68_qWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000068`).  **`MP_14 P_68` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  `k⟦t⟧` is a Bézout domain, `k⟦t⟧⟦X⟧` is not. -/
@[dart_metaproperty]
theorem not_MP_14_P_68 : ¬ MP_14.{u} P_68 := by
  intro h
  have hW : P_68.left PSDvrWitness.{u} := ⟨inferInstance, inferInstance⟩
  have hS : IsBezout (PowerSeries PSDvrWitness.{u}) := (h (R := PSDvrWitness.{u}) hW).2
  refine not_isPrincipal_psBadIdeal ?_
  rw [psBadIdeal_eq]
  exact IsBezout.iff_span_pair_isPrincipal.mp hS _ _

end

/-- **`MP_11` (locality) fails for `P_68`**, DART-unrecorded.  Every stalk of
`BooleanWitness` is a field, hence a Bézout domain; `BooleanWitness` is not a domain.  Engine:
`not_MP_11_of_boolean_witness`. -/
@[dart_metaproperty]
theorem not_MP_11_P_68 : ¬ MP_11.{u} P_68 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact ⟨inferInstance, inferInstance⟩)
    (fun h => not_isDomain_booleanWitness h.1)

end DartLean
