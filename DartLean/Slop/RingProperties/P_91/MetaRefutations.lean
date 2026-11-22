module

public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Rings.R_100114.Properties
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Idealization.LocalizationMatlisIdealization
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_122.Properties
public import DartLean.Slop.RingTheorems.T_230

@[expose] public section

/-! # Hand-written refutations for `P_91` -/

namespace DartLean

/-- **Matrix rings — REFUTED**, on Clark's uniserial ring `R_54 = T(ℤ_(2), ℤ(2^∞))`.  `R_54` is a
(left) dual ring (`P_91_left_R_54`).  If `M₂(R_54)` were left dual, then — `R_54` being
commutative — `M₂(R_54) ≅ M₂(R_54)ᵐᵒᵖ` by transposition would make it right dual too, and `T_200`
would make it left continuous; but `M₂(R_54)` is not even left CS
(`R_54.not_P_91_left_matrix_ulift`). -/
@[dart_metaproperty]
theorem not_MP_2_P_91.{u} : ¬ MP_2.{u} P_91 := fun h =>
  R_54.not_P_91_left_matrix_ulift
    (h (R := ULift.{u} R_54) 2 two_pos (P_91.ulift_iff.mpr P_91_left_R_54))

/-- `PROP_000091` (dual ring) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_91` (`NakayamaCycle.P_91_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_91_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_91.{u} : ¬ MP_7.{u} P_91 :=
  R_217_cornerOf_nakA.not_MP_7 (P_91.ulift_iff.mpr NakayamaCycle.P_91_left_nakA)
    (fun h => not_P_91_left_R_217 (P_91.ulift_iff.mp h))

/-- `PROP_000091` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_91.{u} : ¬ MP_10.{u} P_91 :=
  R_100015.not_MP_10_of_R_25 (P_91.ulift_iff.mpr P_91_left_R_25)
    (fun h => R_100015.not_P_91_C (P_91.ulift_iff.mp h))

/-- `PROP_000091` does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: the Nagata idealization `R = ℚ⟦x⟧⟦y⟧ ⋉ E(ℚ)` of the injective hull of the residue field
(`DartLean/Slop/Idealization/LocalizationMatlisIdealization.lean`) is self-injective with a minimum nonzero
ideal, hence pseudo-Frobenius, while `R[1/(x, 0)] ≅ ℚ⟦x⟧⟦y⟧[1/x]` is a domain that is not a
field. -/
@[dart_metaproperty]
theorem not_MP_9_P_91.{u} : ¬ MP_9.{u} P_91 :=
  (LocMatlis.localizationOf (K := ℚ)).not_MP_9 (P_91.ulift_iff.mpr LocMatlis.P_91_MR)
    (fun h => LocMatlis.not_P_91_TL (P_91.ulift_iff.mp h))

section

universe u

/-- A field is a dual ring: its only ideals are `⊥` (whose right annihilator is everything, whose
left annihilator is `⊥`) and `⊤` (whose right annihilator is `0`, whose left annihilator is
everything). -/
theorem P_91_f2Witness : P_91.left F2Witness.{u} := by
  intro B
  rcases Ideal.eq_bot_or_top B with rfl | rfl
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_bot]
    constructor
    · intro hx
      simpa using hx 1 (by simp)
    · rintro rfl y _; simp
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_top, iff_true]
    intro y hy
    have hy1 := hy 1 (by simp)
    have hy0 : y = 0 := by simpa using hy1
    simp [hy0]

/-- **`∏_ℕ 𝔽₂` is not a dual ring.**  The ideal `B` of finitely supported tuples has
`r.ann(B) = 0` — the coordinate idempotents `Pi.single j 1` already lie in `B` — so
`l.ann(r.ann B)` is the whole ring, while `1 ∉ B`. -/
theorem not_P_91_piBooleanWitness : ¬ P_91.left PiBooleanWitness.{u} := by
  classical
  intro h
  set B : Ideal PiBooleanWitness.{u} :=
    PiSocle.finsuppIdeal (R := fun _ : BoolIndex.{u} => F2Witness.{u}) with hB
  have hsingle : ∀ j : BoolIndex.{u},
      (Pi.single j (1 : F2Witness.{u}) : PiBooleanWitness.{u}) ∈ B := by
    intro j
    refine (Set.finite_singleton j).subset fun k hk => ?_
    rw [Set.mem_singleton_iff]
    by_contra hcon
    exact hk (by simp [hcon])
  have hone : (1 : PiBooleanWitness.{u}) ∈ (B : Set PiBooleanWitness.{u}) := by
    rw [← h B]
    intro y hy
    rw [one_mul]
    funext j
    have := congrFun (hy _ (hsingle j)) j
    simpa using this
  -- but `1` has infinite support
  have : ({k : BoolIndex.{u} | (1 : PiBooleanWitness.{u}) k ≠ 0}).Finite := hone
  refine Set.infinite_univ (α := BoolIndex.{u}) (this.subset fun k _ => ?_)
  simp

/-- **`MP_6` is FALSE for `P_91`.** -/
@[dart_metaproperty]
theorem not_MP_6_P_91 : ¬ MP_6.{u} P_91 := by
  refine not_MP_6_of_booleanWitness P_91_f2Witness fun h => not_P_91_piBooleanWitness ?_
  exact P_91.well_defined piBooleanWitnessEquiv.symm h

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000091`). -/

open PowerSeries in
/-- **`R⟦X⟧` is never a left dual ring**, for any nontrivial `R`: the principal left ideal
`(X)` is proper, but its double annihilator is everything.  Indeed `r((X)) = 0` because left
multiplication by `X` is injective on `R⟦X⟧`, so `l(r((X))) = l(0) = R⟦X⟧ ⊋ (X)`. -/
theorem not_P_91_powerSeries {R : Type u} [Ring R] [Nontrivial R] : ¬ P_91.left R⟦X⟧ := by
  intro h
  have hB := h (Ideal.span {(X : R⟦X⟧)})
  have h1 : (1 : R⟦X⟧) ∈ {x : R⟦X⟧ | ∀ y : R⟦X⟧,
      (∀ b ∈ (Ideal.span {(X : R⟦X⟧)} : Ideal R⟦X⟧), b * y = 0) → x * y = 0} := by
    intro y hy
    rw [eq_zero_of_X_mul_eq_zero (hy X (Ideal.subset_span rfl)), mul_zero]
  rw [hB] at h1
  exact one_notMem_span_X h1

end

section

universe u

/-- A field is a dual ring (the argument of `P_91_f2Witness`, for an arbitrary field). -/
theorem P_91_of_isField {K : Type u} [CommRing K] (hK : IsField K) : P_91.left K := by
  let := hK.toField
  intro B
  rcases Ideal.eq_bot_or_top B with rfl | rfl
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_bot]
    constructor
    · intro hx
      simpa using hx 1 (by simp)
    · rintro rfl y _; simp
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_top, iff_true]
    intro y hy
    have hy1 := hy 1 (by simp)
    have hy0 : y = 0 := by simpa using hy1
    simp [hy0]

/-- **`MP_11` ("is local") is FALSE for `P_91`.**  DART-unrecorded.  Every stalk of `∏_ℕ 𝔽₂` is a
field, hence a dual ring (`P_91_of_isField`), but `∏_ℕ 𝔽₂` is not (`not_P_91_piBooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_91 : ¬ MP_11.{u} P_91 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_91_of_isField hK)
    (fun h => not_P_91_piBooleanWitness (P_91.well_defined piBooleanWitnessEquiv.symm h))

end

end DartLean
