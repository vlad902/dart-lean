module

public import DartLean.Slop.Rings.R_100200.QuadrantCrossWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Localization.LocalizationBooleanFin
public import DartLean.Slop.CSContinuous.MatrixPolyNotQuasiContinuous
public import DartLean.Slop.Rings.R_12.P_generated
public import DartLean.Slop.Rings.R_52.EvConstBooleanWitness
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.RingProperties.P_106.Meta
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_109`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000109` (quasi-continuous) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_109` (`NakayamaCycle.P_109_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_109_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_109.{u} : ¬ MP_7.{u} P_109 :=
  R_217_cornerOf_nakA.not_MP_7 (P_109.ulift_iff.mpr NakayamaCycle.P_109_left_nakA)
    (fun h => not_P_109_left_R_217 (P_109.ulift_iff.mp h))

/-- `PROP_000109` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_109.{u} : ¬ MP_10.{u} P_109 :=
  R_100015.not_MP_10_of_R_25 (P_109.ulift_iff.mpr P_109_left_R_25)
    (fun h => R_100015.not_P_109_C (P_109.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000109` does not satisfy `METAPROP_000009` (localization).
`B = ∏_{ℕ×ℕ} 𝔽₂` is quasi-continuous (self-injective, `T_89`, `T_138`); its localization at the indicators of cofinite sets is
`P(ℕ×ℕ)/fin`, which is not CS (a non-complete Boolean algebra).
Engine: `DartLean/Slop/Localization/LocalizationBooleanFin.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_109.{u} : ¬ MP_9.{u} P_109 :=
  fun h => LocBoolFin.not_isCSRing_T (h LocBoolFin.S (T_138 (T_89 LocBoolFin.P_80_B))).1

/-! ## `MP_2` (matrix rings) and `MP_1` (Morita) — **REFUTED** -/

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  Witness `M₂(ℚ) = R_12 ⟨2⟩` (semisimple, IN, `P_106_left_R_12`; quasi-continuous by
`T_158`).  In `M₂(ℚ)[X] ≅ M₂(ℚ[X])` and `M₂(ℚ)⟦X⟧ ≅ M₂(ℚ⟦X⟧)` the idempotents `!![1,0;0,0]` and
`!![1,X;0,0]` generate independent left ideals whose sum is not a summand, so these rings are not
quasi-continuous, hence (`T_158`) not IN (`DartLean/Slop/CSContinuous/MatrixPolyNotQuasiContinuous.lean`). -/

/-- `MP_12` fails for `PROP_000109` (quasi-continuous). -/
@[dart_metaproperty]
theorem not_MP_12_P_109.{u} : ¬ MP_12.{u} P_109 :=
  (show PolynomialRingOf (Polynomial (R_12 ⟨2, by norm_num⟩)) (R_12 ⟨2, by norm_num⟩) from
      ⟨RingEquiv.refl _⟩).not_MP_12
    (P_109.ulift_iff.mpr (T_158 (P_106_left_R_12 _)))
    (fun h => MatrixNotQC.not_P_109_polynomial_matrix ℚ (P_109.ulift_iff.mp h))

/-- `MP_14` fails for `PROP_000109` (quasi-continuous). -/
@[dart_metaproperty]
theorem not_MP_14_P_109.{u} : ¬ MP_14.{u} P_109 :=
  (show PowerSeriesOf (PowerSeries (R_12 ⟨2, by norm_num⟩)) (R_12 ⟨2, by norm_num⟩) from
      ⟨RingEquiv.refl _⟩).not_MP_14
    (P_109.ulift_iff.mpr (T_158 (P_106_left_R_12 _)))
    (fun h => MatrixNotQC.not_P_109_powerSeries_matrix ℚ (P_109.ulift_iff.mp h))

section

universe u

/-- A field is quasi-continuous: every ideal is `⊥` or `⊤`, hence a direct summand, essential in
itself. -/
theorem P_109_of_isField {K : Type u} [CommRing K] (hK : IsField K) : P_109.left K := by
  let := hK.toField
  have hc : ∀ I : Ideal K, ∃ J : Ideal K, IsCompl I J := fun I => by
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · exact ⟨⊤, isCompl_bot_top⟩
    · exact ⟨⊥, isCompl_top_bot⟩
  exact ⟨fun N => ⟨N, hc N, le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩,
    fun e f _ _ _ => hc _⟩

/-- **`MP_11` ("is local") is FALSE for `P_109`.**  DART-unrecorded.  `EvConstBW` (eventually-constant
`𝔽₂`-sequences, DART's `R_52`) is Boolean, so every stalk is a field, hence quasi-continuous
(`P_109_of_isField`); but it is not even CS (`EvConstBW.not_P_110`), and quasi-continuity contains
the CS condition. -/
@[dart_metaproperty]
theorem not_MP_11_P_109 : ¬ MP_11.{u} P_109 :=
  not_MP_11_of_boolean_witness EvConstBW.boolean (fun hK => P_109_of_isField hK)
    (fun h => EvConstBW.not_P_110 (fun I _ => h.1 I))

end

/-- **`MP_13` (`I`-adic completion) is FALSE for `P_109`.**  DART-unrecorded.  The domain
`R = ℚ[ℚ≥0 × ℚ≥0]` is IN, hence quasi-continuous and CS (`P_106_of_isDomain`, `T_158`, `T_157`); the
ideal `I` of open-quadrant monomials is idempotent, so the `I`-adic completion is `R ⧸ I`, the
coordinate cross `ℚ[x^ℚ≥0] ×_ℚ ℚ[y^ℚ≥0]`, which is not CS (`(x̄) ⊓ (ȳ) = 0`, no idempotent
separates them).  See `DartLean/Slop/Rings/R_100200/QuadrantCrossWitness.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_109.{u} : ¬ MP_13.{u} P_109 :=
  not_MP_13_of_idempotent_ideal (R_100200.I (ULift.{u} ℚ)) (R_100200.I_ne_top _)
    (R_100200.I_mul_self _) (T_158 (P_106_of_isDomain _))
    (fun h => R_100200.not_P_110_S _ (T_157 h))

end DartLean
