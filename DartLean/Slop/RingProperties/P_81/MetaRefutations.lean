module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.Rings.R_100102.Properties
public import DartLean.Slop.Rings.R_122.Properties
public import DartLean.Slop.Rings.R_100030.Def
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_81` -/

namespace DartLean

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000081` does not satisfy `METAPROP_000009` (localization; Kasch):
`R = A ⋉ k` for `A = k⟦x⟧⟦y⟧`, `k = A ⧸ 𝔪`, is local with `(0, 1)` annihilating every non-unit,
so every maximal ideal has nonzero annihilator and `R` is Kasch
(`p81_left_of_forall_isMaximal_ann`).
Inverting `s = (x, 0)` kills `0 ⋉ k`, so `T = R[1/s]` embeds in `Frac A` (`idIota_injective`): a
domain that is not a field (`(y, 0)` is a nonzero non-unit), hence has zero socle
(`socle_eq_bot_of_isReduced`) and is not Kasch (`T_92`).
Engine: `DartLean/Slop/Rings/R_100030/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_81.{u} : ¬ MP_9.{u} P_81 :=
  fun h => not_P_81_nlIdealLoc (h (Submonoid.powers idS) P_81_nlIdeal)

/-- `PROP_000081` (Kasch) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_81` (`NakayamaCycle.P_81_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_81_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_81.{u} : ¬ MP_7.{u} P_81 :=
  R_217_cornerOf_nakA.not_MP_7 (P_81.ulift_iff.mpr NakayamaCycle.P_81_left_nakA)
    (fun h => not_P_81_left_R_217 (P_81.ulift_iff.mp h))

section

universe u

/-- A field is Kasch: its only maximal left ideal is `⊥`, whose right annihilator is everything. -/
theorem P_81_f2Witness : P_81.left F2Witness.{u} := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  have hbot : m = ⊥ := (Ideal.eq_bot_or_top m).resolve_right hm.ne_top
  exact ⟨1, one_ne_zero, fun x hx => by rw [hbot] at hx; simp [Ideal.mem_bot.mp hx]⟩

/-- **`MP_6` is FALSE for `P_81`.** -/
@[dart_metaproperty]
theorem not_MP_6_P_81 : ¬ MP_6.{u} P_81 := by
  refine not_MP_6_of_booleanWitness P_81_f2Witness fun h => not_P_81_piBooleanWitness ?_
  exact P_81.well_defined piBooleanWitnessEquiv.symm h

/-- **`MP_10` is FALSE for `PROP_000081` (Kasch).**  The trivial extension
`R = End_C(C^{(ℕ)}) ⋉ End_C(C^{(ℕ)})^∨` (`C = ∏_ℕ 𝔽₂`, dual over `𝔽₂`) is left Kasch, but its
centre is `C`, which is not Kasch.  This is `R_100102`; see
`DartLean/Slop/Rings/R_100102/Properties.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_81 : ¬ MP_10.{u} P_81 := fun h =>
  R_100102.not_center_kasch.{u} (h R_100102.kasch.{u})

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000081`). -/

open PowerSeries in
/-- **`R⟦X⟧` is never left Kasch**, for any nontrivial ring `R`.  Krull gives a maximal left ideal
`𝔪`, so the simple module `R⟦X⟧ ⧸ 𝔪` exists; the Kasch condition would embed it as a *simple left
ideal* of `R⟦X⟧`, and a power series ring has none at all
(`not_isSimpleModule_ideal_powerSeries`, i.e. `socle R⟦X⟧ = ⊥`). -/
theorem not_P_81_powerSeries {R : Type u} [Ring R] [Nontrivial R] :
    ¬ P_81.left R⟦X⟧ := by
  intro h
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R⟦X⟧
  obtain ⟨I, hI, -⟩ := h (R⟦X⟧ ⧸ 𝔪) (isSimpleModule_iff_isCoatom.2 h𝔪.out)
  exact not_isSimpleModule_ideal_powerSeries I hI

end

/-- **`MP_11` ("is local") is FALSE for `P_81` (Kasch).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` is the field `𝔽₂` (`isField_localizationAtPrime_of_boolean`), and a field is
Kasch (its only maximal ideal is `⊥`, annihilated by `1`), but `∏_ℕ 𝔽₂` is not Kasch
(`not_P_81_piBooleanWitness`: a maximal ideal containing the finitely supported tuples has zero
annihilator). -/
@[dart_metaproperty]
theorem not_MP_11_P_81.{u} : ¬ MP_11.{u} P_81 := by
  refine not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
    have hbot : m = ⊥ := (Ideal.eq_bot_or_top m).resolve_right hm.ne_top
    exact ⟨1, one_ne_zero, fun x hx => by rw [hbot] at hx; simp [Ideal.mem_bot.mp hx]⟩
  · intro h
    exact not_P_81_piBooleanWitness (P_81.well_defined piBooleanWitnessEquiv.symm h)

end DartLean
