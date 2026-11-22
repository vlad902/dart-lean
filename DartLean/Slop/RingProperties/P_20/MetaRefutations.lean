module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_20`

Hand-written `not_MP_<k>_P_20` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_20` -/

/-- **Being semiprimary is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000020`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A Boolean ring is semiprimitive (`jacobson_eq_bot_of_boolean`: `x ∈ J` gives `1 - x` a unit and
`(1 - x) * x = x - x² = 0`), so `BooleanWitness ⧸ J ≅ BooleanWitness`
(`booleanWitnessQuotJacobsonEquiv`) and the quotient inherits every failure of the ring itself.  Every field is semiprimary, but a
semiprimary ring has `R ⧸ J` Artinian, and `BooleanWitness ⧸ J ≅ BooleanWitness` is not
(`not_isArtinianRing_quot_jacobson_booleanWitness`).  Note the *other* conjunct is satisfied by
the witness: `J(BooleanWitness) = ⊥` is nilpotent.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_20 : ¬ MP_11 P_20 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact (inferInstance : IsSemiprimaryRing K)
  · intro h
    have hs : IsSemiprimaryRing BooleanWitness := h
    exact not_isArtinianRing_quot_jacobson_booleanWitness inferInstance

/-- A field is semiprimary. -/
theorem P_20_f2Witness : P_20.left F2Witness.{u} := by
  have hj : Ring.jacobson F2Witness.{u} = ⊥ := IsSemisimpleRing.jacobson_eq_bot F2Witness.{u}
  refine ⟨?_, ⟨1, ?_⟩⟩
  · exact inferInstance
  · rw [hj]
    simp

/-- **`∏_{n ∈ ℕ} 𝔽₂` is not semiprimary**: `B ⧸ J(B) ≅ B` is not Artinian, hence not semisimple. -/
theorem not_P_20_booleanWitness : ¬ P_20.left BooleanWitness.{u} := fun h => by
  have _ : IsSemisimpleRing (BooleanWitness.{u} ⧸ Ring.jacobson BooleanWitness.{u}) :=
    h.isSemisimpleRing
  exact not_isArtinianRing_quot_jacobson_booleanWitness.{u} inferInstance

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_20 : ¬ MP_6.{u} P_20 :=
  not_MP_6_of_booleanWitness P_20_f2Witness not_P_20_booleanWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000020`).

`R⟦X⟧` is **never** semiprimary, for any nontrivial `R` — so the failure is not about the
hypothesis at all, and the witness can be taken to be a field (`F2Witness`, semiprimary by
`P_20_f2Witness`).

The nilpotency conjunct is what breaks: `X ∈ J(R⟦X⟧)` for every ring `R`
(`X_mem_jacobson_powerSeries`, from `mem_jacobson_powerSeries_iff : f ∈ J(R⟦X⟧) ↔ constantCoeff f
∈ J(R)`), and `X` is not nilpotent, so `J(R⟦X⟧)` is never a nilpotent ideal
(`not_isNilpotent_jacobson_powerSeries`).  The *semisimplicity* conjunct, by contrast, survives
happily — `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` — which is exactly why `MP_14_P_24` (semilocal) is **true**
while this is false.  `P_20` is thus a clean example of the two conjuncts of a "semi-X" property
splitting under `MP_14`. -/

end DartLean
