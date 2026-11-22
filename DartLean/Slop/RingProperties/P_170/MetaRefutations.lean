module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Rings.R_100071.Def
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Products.PiBooleanProducts

@[expose] public section

/-! # Hand-written refutations for `P_170` -/

namespace DartLean

open LocNonLocal

/-- DaRT-unrecorded: `PROP_000170` does not satisfy `METAPROP_000009` (localization).
`R = k⟦x⟧⟦y⟧` is complete Noetherian local, hence linearly compact (`T_536`); `T = k⟦x⟧⟦y⟧[1/(x+y)]`
(`LocNonLocal.NLWitness`) would then be semiperfect (`T_521`), but it is a non-local domain.
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_170.{u} : ¬ MP_9.{u} P_170 :=
  fun h => not_P_170_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB
    (h (Submonoid.powers nlS) (P_170_base NLBase))

/-- DaRT-unrecorded: `PROP_000170` does not satisfy `METAPROP_000014` (power series).  The Hahn
valuation ring `O ⊆ HahnSeries ℚ k` is maximal, hence linearly compact, but `O⟦X⟧` is not: `O`
has the strictly ascending chain `(t^{1/1}) ⊊ (t^{1/1}, t^{1/2}) ⊊ ⋯`.
Engine: `DartLean/Slop/Rings/R_100071/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_170.{u} : ¬ MP_14.{u} P_170 := fun h =>
  R_100071.not_P_170_left_powerSeries_hahnO (ULift.{u} ℚ)
    (h (R_100071.P_170_left_hahnO (ULift.{u} ℚ)))

/-- `PROP_000170` (linearly compact) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_170`, while its centre `{a + c v : s a = a}`
does not: `Z(R)` has infinite uniform dimension (`not_P_85_Z`, via `T_520`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_170.{u} : ¬ MP_10.{u} P_170 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_170_left_R
    JensenJondrupCenter.not_P_170_Z

section

universe u

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_170 : ¬ MP_6.{u} P_170 :=
  not_MP_6_of_booleanWitness (P_170_of_finite (R := F2Witness.{u})) DartLean.not_P_170_left_booleanWitness

end

/-- **`MP_11` ("is local") is FALSE for `P_170`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_170` (`P_170_left_of_isField`), but `∏_ℕ 𝔽₂` is not linearly compact: that would force finite
uniform dimension (`T_520`), refuted by the coordinate idempotents (`not_P_85_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_170.{u} : ¬ MP_11.{u} P_170 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_170_left_of_isField hK)
    not_P_170_left_booleanWitness

end DartLean
