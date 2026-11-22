module

public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.RingMetaProperty
public import DartLean.Slop.Framework.DivisionRingRefutation
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.Henselian.Basic

@[expose] public section

namespace DartLean

/-- `QWitness = ULift ℚ` is a division ring: nonzero elements of a field are units. -/
theorem P_2_qWitness.{u} : P_2 QWitness.{u} :=
  ⟨inferInstance, fun _a ha => isUnit_iff_ne_zero.mpr ha⟩

/-- DaRT: `PROP_000002` (division ring) is not stable under finite products
(`METAPROP_000005`), witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime)
`≅` a finite product of fields: each factor is a division ring but the product has zero
divisors. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically:
a division ring is a domain (`IsDivisionRing.toDivisionRing` + `DivisionRing.isDomain`), and
`PiDomainObstruction.not_MP_5_of_isDomain` kills every domain-implying property at the
coordinate idempotent of a two-fold product. DaRT does not record `METAPROP_000006` for
`PROP_000002` (only `MP_5`). -/
@[dart_metaproperty]
theorem not_MP_5_P_2.{u} : ¬ MP_5.{u} P_2 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_2)
    (fun h => letI := h.toDivisionRing; inferInstance) QWitness.{u} P_2_qWitness

open PowerSeries in
/-- `R⟦X⟧` is never a division ring: for nontrivial `R`, `X` is a nonzero non-unit (its constant
coefficient is `0`); for trivial `R`, `R⟦X⟧` is trivial. -/
theorem not_P_2_powerSeries (R : Type*) [Ring R] : ¬ P_2.left R⟦X⟧ := by
  intro h
  have hnt : Nontrivial R⟦X⟧ := h.nontrivial
  have hR : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with hs | hn
    · exact absurd (⟨fun a b => PowerSeries.ext fun n => Subsingleton.elim _ _⟩ :
        Subsingleton R⟦X⟧) (not_subsingleton_iff_nontrivial.2 hnt)
    · exact hn
  refine not_P_2_of_not_isUnit (x := (X : R⟦X⟧)) X_ne_zero (fun hu => ?_) h
  simpa using hu.map (constantCoeff (R := R))

/-- **Arbitrary (not necessarily full) corners — REFUTED.** `MP_7` places no restriction on
the idempotent, so `e = 0` is legal, and `0·R·0` is the zero ring
(`subsingleton_corner_zero`); `IsDivisionRing` forces `Nontrivial`, so the zero ring fails
`P_2` while `QWitness` satisfies it, refuting `MP_7 P_2` outright
(`not_MP_7_of_isDomain`, via `IsDivisionRing.toDivisionRing` + `DivisionRing.isDomain`). -/
@[dart_metaproperty]
theorem not_MP_7_P_2.{u} : ¬ MP_7.{u} P_2 :=
  not_MP_7_of_isDomain (P := P_2) (fun h => letI := h.toDivisionRing; inferInstance)
    P_2_qWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_2` -/

/-- **Being a division ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000002`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a division ring, but in
`BooleanWitness` the coordinate idempotent `e₀` is a nonzero non-unit: if it were a unit,
`e₀ * e₁ = 0` would force `e₁ = 0`.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_2 : ¬ MP_11 P_2 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨inferInstance, fun a ha => isUnit_iff_ne_zero.mpr ha⟩
  · intro h
    have hu : IsUnit (booleanWitnessIdem 0) :=
      h.forall_isUnit _ (booleanWitnessIdem_ne_zero 0)
    exact booleanWitnessIdem_ne_zero 1
      (hu.mul_right_eq_zero.mp (booleanWitnessIdem_mul_eq_zero (by decide)))

end DartLean
