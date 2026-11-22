module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Triangular.CenterTwoLocal
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_25.Def
public import Mathlib.RingTheory.PicardGroup
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Hand-written refutations for `P_25` -/

namespace DartLean

open LocNonLocal

/-- DaRT-unrecorded: `PROP_000025` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is local, hence semiperfect (`T_96`); `T = k⟦x⟧⟦y⟧[1/(x+y)]` (`LocNonLocal.NLWitness`)
is a non-local domain, and a semiperfect commutative domain is local (via clean, `T_101`).
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_25.{u} : ¬ MP_9.{u} P_25 :=
  fun h => not_P_25_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB
    (h (Submonoid.powers nlS) (P_25_base NLBase))

/-- DaRT-unrecorded: `PROP_000025` (semiperfect) does not pass to the centre (`METAPROP_000010`).
`R = [[ℤ_(2), ℚ], [0, ℤ_(3)]]` is semiperfect (`CenterTwoLocal.P_25_R`), and its centre
`ℤ_(2) ∩ ℤ_(3)` is a domain with two maximal ideals, so the idempotent `3 ≡ (1, 0)` of
`Z/J(Z) ≅ 𝔽₂ × 𝔽₃` does not lift (`CenterTwoLocal.not_P_26_Zc`). First, J. Algebra 381 (2013) §6. -/
@[dart_metaproperty]
theorem not_MP_10_P_25.{u} : ¬ MP_10.{u} P_25 :=
  CenterTwoLocal.not_MP_10_of_R (P_25.ulift_iff.mpr CenterTwoLocal.P_25_R)
    (fun h => CenterTwoLocal.not_P_25_Zc (P_25.ulift_iff.mp h))

section

universe u

/-- A field is semiperfect: it is Artinian modulo its (trivial) radical, and every element whose
class is idempotent is already idempotent, since `J = ⊥`. -/
theorem P_25_f2Witness : P_25.left F2Witness.{u} := by
  refine ⟨P_24_f2Witness, ?_⟩
  rw [P25.liftRad_iff]
  intro x hx
  refine ⟨x, ?_, by simp⟩
  have hj : Ring.jacobson F2Witness.{u} = ⊥ :=
    IsSimpleModule.jacobson_eq_bot F2Witness.{u} F2Witness.{u}
  rw [hj, Ideal.mem_bot, sub_eq_zero] at hx
  exact hx

/-- **Arbitrary products — REFUTED.**  Every field is semiperfect, but `∏_{n ∈ ℕ} 𝔽₂` is not even
semilocal (`not_isArtinianRing_quot_jacobson_booleanWitness`), so it is not semiperfect. -/
@[dart_metaproperty]
theorem not_MP_6_P_25 : ¬ MP_6.{u} P_25 :=
  not_MP_6_of_booleanWitness P_25_f2Witness
    (fun h => not_isArtinianRing_quot_jacobson_booleanWitness h.1)

end

/-! ### `MP_11` (locality) is **FALSE** for `P_25` -/

/-- **`MP_11` is FALSE for `P_25` (semiperfect).**  DART-unrecorded.  Every stalk of
`BooleanWitness = ∏ 𝔽₂` is a field, hence local, hence semiperfect (`T_96`); but semiperfect
rings are semilocal (`T_103`) and `BooleanWitness ⧸ J ≅ BooleanWitness` is not Artinian. -/
@[dart_metaproperty]
theorem not_MP_11_P_25 : ¬ MP_11.{u} P_25 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    (fun h => not_isArtinianRing_quot_jacobson_booleanWitness (T_103.mp h).2)
  intro K _ hK
  let _ : Field K := hK.toField
  exact T_96 (inferInstance : IsLocalRing K)

end DartLean
