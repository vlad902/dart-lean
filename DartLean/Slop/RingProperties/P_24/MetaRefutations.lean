module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.RingProperties.P_24.Meta
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-! # Hand-written refutations for `P_24` (semilocal) -/

namespace DartLean

/-- DaRT-unrecorded: `PROP_000024` does not satisfy `METAPROP_000009` (localization).
`R_61 = ℚ[X, Y]_{(X, Y)}` is local, so it has `P_24`; its localization `T = R_61[1/x]`
(`LocR61.T61`) does not: `T ⧸ J(T)` is not even von Neumann regular (`LocR61.not_P_31_T61`, then `T_100`).
Engine: `DartLean/Slop/Rings/R_61/LocalizationAwayX.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_24.{u} : ¬ MP_9.{u} P_24 :=
  LocR61.localizationOf.not_MP_9 (P_24.ulift_iff.mpr LocR61.P_24_R_61')
    (fun h => LocR61.not_P_24_T61 (P_24.ulift_iff.mp h))

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_24` -/

/-- **Being semilocal (Artinian modulo the radical) is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000024`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A Boolean ring is semiprimitive (`jacobson_eq_bot_of_boolean`: `x ∈ J` gives `1 - x` a unit and
`(1 - x) * x = x - x² = 0`), so `BooleanWitness ⧸ J ≅ BooleanWitness`
(`booleanWitnessQuotJacobsonEquiv`) and the quotient inherits every failure of the ring itself.  For a field `K ⧸ J(K) ≅ K` is Artinian, but
`BooleanWitness ⧸ J` is `BooleanWitness`, which is not
(`not_isArtinianRing_quot_jacobson_booleanWitness`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_24 : ¬ MP_11 P_24 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    not_isArtinianRing_quot_jacobson_booleanWitness
  intro K _ hK
  let _ : Field K := hK.toField
  exact (inferInstance : IsArtinianRing (K ⧸ Ring.jacobson K))

/-- **Arbitrary products — REFUTED.**  Every field is semilocal, but `B = ∏_{n ∈ ℕ} 𝔽₂` is Boolean,
hence semiprimitive (`jacobson_eq_bot_of_boolean`), so `B ⧸ J(B) ≅ B` is not Artinian
(`not_isArtinianRing_quot_jacobson_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_6_P_24 : ¬ MP_6.{u} P_24 :=
  not_MP_6_of_booleanWitness P_24_f2Witness not_isArtinianRing_quot_jacobson_booleanWitness

end

end DartLean
