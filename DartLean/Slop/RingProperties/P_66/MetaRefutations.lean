module

public import DartLean.Slop.Rings.R_100182.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_66.Properties
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-! # Hand-written refutations for `P_66` (principal ideal ring) -/

namespace DartLean

/-- `PROP_000066` (principal ideal ring) does not pass to full corners (`METAPROP_000008`).
Witness: `M₂(A₁(ℚ))` (`A₁ = R_66`, the first Weyl algebra) is a left principal ideal ring
(McConnell–Robson 7.11.7, `R_66.isPrincipalIdealRing_matrix`), and its full corner at `E₀₀` is
`A₁(ℚ)`, which is not (`not_P_66_left_R_66`, Stafford's ideal). -/
@[dart_metaproperty]
theorem not_MP_8_P_66.{u} : ¬ MP_8.{u} P_66 :=
  (MatrixPatterns.fullCornerOf (B := R_66) (n := 2) (by norm_num)).not_MP_8
    (P_66.ulift_iff.mpr P_66_left_matrix_R_66)
    (fun h => not_P_66_left_R_66 (P_66.ulift_iff.mp h))

/-- DaRT-unrecorded: **the centre of a principal ideal domain need not be one** (`MP_10`).
Witness: Cohn's skew Laurent series ring `R' = A((x; σ))`, `A = ℂ[T, T⁻¹]`, `σ` = conjugation
composed with `T ↦ T⁻¹` (`DartLean/Slop/Rings/R_100182/Def.lean`; Cohn, *Free Ideal Rings and
Localization in General Rings*, CUP 2006, Prop. 6.3.3/Thm. 6.3.7): `R'` is a left PID, while
`Z(R')` is not even Bézout. -/
@[dart_metaproperty]
theorem not_MP_10_P_66.{u} : ¬ MP_10.{u} P_66 := fun h =>
  R_100182.not_P_66_left_center <| P_66.ulift_iff.mp <| P_66.well_defined
    ((Subring.centerCongr (ULift.ringEquiv (R := R_100182.R'))).trans
      (ULift.ringEquiv (R := Subring.center R_100182.R')).symm)
    (h (P_66.ulift_iff.mpr R_100182.P_66_left_R'))

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_66` -/

/-- **Being a principal ideal ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000066`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a principal ideal ring, but
a principal ideal ring is Noetherian and `BooleanWitness` is not
(`not_isNoetherianRing_booleanWitness`).  Sharper: `BooleanWitness` even fails ACCP
(`not_MP_11_P_88`), so no chain-condition weakening rescues this.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_66 : ¬ MP_11 P_66 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact (inferInstance : IsPrincipalIdealRing K)
  · intro h
    have hp : IsPrincipalIdealRing _ := h
    exact not_isNoetherianRing_booleanWitness inferInstance

/-- **Arbitrary products — REFUTED.**  Every field is a principal ideal ring, but a principal ideal
ring is Noetherian and `∏_{n ∈ ℕ} 𝔽₂` is not (`not_isNoetherianRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_6_P_66 : ¬ MP_6.{u} P_66 :=
  not_MP_6_of_booleanWitness (inferInstance : IsPrincipalIdealRing F2Witness.{u})
    (fun h => by
      have _ : IsPrincipalIdealRing BooleanWitness.{u} := h
      exact not_isNoetherianRing_booleanWitness inferInstance)

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000066`).  **`MP_14 P_66` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  `k⟦t⟧` is a principal ideal ring, `k⟦t⟧⟦X⟧` is not. -/
@[dart_metaproperty]
theorem not_MP_14_P_66 : ¬ MP_14.{u} P_66 := by
  intro h
  have hW : P_66.left PSDvrWitness.{u} := by
    dsimp [P_66, RingProperty.left]; infer_instance
  have hS := h (R := PSDvrWitness.{u}) hW
  exact not_isPrincipal_psBadIdeal (hS.principal psBadIdeal)

end

end DartLean
