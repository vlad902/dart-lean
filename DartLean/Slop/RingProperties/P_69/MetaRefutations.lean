module

public import DartLean.Slop.RingProperties.P_69.Meta
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Rings.R_100229.KerrPowerSeriesOreWitness
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.RingProperties.P_69.Def

@[expose] public section

section

universe v w

namespace DartLean

/-- `P_69` (Ore domain) is invariant under `ULift`. -/
theorem P_69.ulift_iff : RingPropertyULifts.{v, w} P_69 P_69 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mp h1, P_94_transfer ULift.ringEquiv h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mpr h1, P_94_transfer ULift.ringEquiv.symm h2⟩

end DartLean

end

namespace DartLean

/-- DaRT: `PROP_000069` (Ore domain) is not stable under finite (`MP_5`) or arbitrary (`MP_6`)
products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product
of fields: each factor is an Ore domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_69.{u} : ¬ MP_5.{u} P_69 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_69) (fun h => h.1) QWitness.{u} P_69_qWitness

/-- **Subrings — REFUTED** (the "division ring ⊇ free algebra" engine, `NonOreDomain`):
`RING_000165 = ℚ⟨x,y⟩` is a subring of its universal field of fractions (the free field,
`FreeField.hasUniversalFieldOfFractions_freeAlgebra`); every division ring has `P_69`
(`NonOreDomain.P_69_left_of_divisionRing`), but `R_165` does not, since `Rx ∩ Ry = 0`
(`not_P_69_left_R_165`). -/
@[dart_metaproperty]
theorem not_MP_3_P_69.{u} : ¬ MP_3.{u} P_69 := by
  obtain ⟨K, _, hK⟩ := NonOreDomain.exists_divisionRing_subringOf_freeAlgebra ℚ (Fin 2)
  exact (show SubringOf R_165 K from hK).not_MP_3
    (P_69.ulift_iff.mpr (NonOreDomain.P_69_left_of_divisionRing K))
    (fun h => not_P_69_left_R_165 (P_69.ulift_iff.mp h))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000069`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct forces `Nontrivial`, so the zero
ring fails `P_69` and `MP_7 P_69` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_69 : ¬ MP_7 P_69 :=
  not_MP_7_of_requires_nontrivial (P := P_69)
    (fun h => haveI := h.1; inferInstance) P_69_qWitness

end

/-- **`MP_11` (locality) fails for `P_69`**, DART-unrecorded.  Every stalk of
`BooleanWitness` is a field, hence an Ore domain; `BooleanWitness` is not a domain.  Engine:
`not_MP_11_of_boolean_witness`. -/
@[dart_metaproperty]
theorem not_MP_11_P_69 : ¬ MP_11.{u} P_69 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact ⟨inferInstance, ⟨inferInstance⟩⟩)
    (fun h => not_isDomain_booleanWitness h.1)

open Polynomial in
/-- **Power series rings — REFUTED** (`METAPROP_000014`, DaRT-unrecorded).  J. W. Kerr, *The power
series ring over an Ore domain need not be Ore*, J. Algebra 75 (1982) 175–177, mirrored to the left:
`R_100229.Rinf` (inside the free field on `x_{ij}`) is an Ore domain but `Rinf⟦t⟧` is not Ore
(`R_100229.exists_witness`). It is a domain, so it refutes `P_94` as well. -/
@[dart_metaproperty]
theorem not_MP_14_P_69.{u} : ¬ MP_14.{u} P_69 := by
  obtain ⟨R, _, h1, h2⟩ := R_100229.exists_witness
  exact (show PowerSeriesOf (PowerSeries R) R from ⟨RingEquiv.refl _⟩).not_MP_14
    (P_69.ulift_iff.mpr h1)
    (fun h => h2 (P_69.ulift_iff.mp h).2)

end DartLean
