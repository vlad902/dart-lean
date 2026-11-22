module

public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Idealization.LocalizationMatlisIdealization
public import DartLean.Slop.RingProperties.P_103.MetaRefutations
public import DartLean.RingProperties.P_78.Def

@[expose] public section

/-! # Hand-written refutations of metaproperties for `P_78` -/

namespace DartLean

section

universe v w

/-- `P_78` (quasi-Frobenius) is invariant under `ULift`. -/
theorem P_78.ulift_iff : RingPropertyULifts.{v, w} P_78 P_78 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P_80.ulift_iff.mp h1, P_103.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P_80.ulift_iff.mpr h1, P_103.ulift_iff.mpr h2⟩

end

/-- `PROP_000078` (pseudo-Frobenius) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_78` (`NakayamaCycle.P_78_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_78_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_78.{u} : ¬ MP_7.{u} P_78 :=
  R_217_cornerOf_nakA.not_MP_7 (P_78.ulift_iff.mpr NakayamaCycle.P_78_left_nakA)
    (fun h => not_P_78_left_R_217 (P_78.ulift_iff.mp h))

/-- `PROP_000078` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_78.{u} : ¬ MP_10.{u} P_78 :=
  R_100015.not_MP_10_of_R_25 (P_78.ulift_iff.mpr P_78_left_R_25)
    (fun h => R_100015.not_P_78_C (P_78.ulift_iff.mp h))

/-- `PROP_000078` does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: the Nagata idealization `R = ℚ⟦x⟧⟦y⟧ ⋉ E(ℚ)` of the injective hull of the residue field
(`DartLean/Slop/Idealization/LocalizationMatlisIdealization.lean`) is self-injective with a minimum nonzero
ideal, hence pseudo-Frobenius, while `R[1/(x, 0)] ≅ ℚ⟦x⟧⟦y⟧[1/x]` is a domain that is not a
field. -/
@[dart_metaproperty]
theorem not_MP_9_P_78.{u} : ¬ MP_9.{u} P_78 :=
  (LocMatlis.localizationOf (K := ℚ)).not_MP_9 (P_78.ulift_iff.mpr LocMatlis.P_78_MR)
    (fun h => LocMatlis.not_P_78_TL (P_78.ulift_iff.mp h))

section

universe u

/-- A field is pseudo-Frobenius: semisimple hence self-injective, and finitely cogenerated because
some member of a family with zero intersection must already be `⊥`. -/
theorem P_78_f2Witness : P_78.left F2Witness.{u} := by
  refine ⟨Module.injective_of_isSemisimpleRing _ _, ?_⟩
  intro κ N hN
  by_cases hall : ∀ a, N a = ⊤
  · exfalso
    rw [show (fun a => N a) = (fun _ => (⊤ : Ideal F2Witness.{u})) from funext hall] at hN
    rw [iInf_top] at hN
    exact absurd hN top_ne_bot
  · simp only [not_forall] at hall
    obtain ⟨a, ha⟩ := hall
    refine ⟨{a}, ?_⟩
    simpa using (Ideal.eq_bot_or_top (N a)).resolve_right ha

/-- **`∏_ℕ 𝔽₂` is not finitely cogenerated**, hence not pseudo-Frobenius: the coordinate ideals
`Nⱼ = {x | xⱼ = 0}` meet in `0`, but every finite subfamily omits some coordinate `k` and so still
contains `Pi.single k 1 ≠ 0`. -/
theorem not_P_78_piBooleanWitness : ¬ P_78.left PiBooleanWitness.{u} := by
  classical
  rintro ⟨-, hfc⟩
  set N : BoolIndex.{u} → Ideal PiBooleanWitness.{u} :=
    fun j => PiSocle.suppIdeal ({j}ᶜ) with hNdef
  have hmem : ∀ (j : BoolIndex.{u}) (x : PiBooleanWitness.{u}), x ∈ N j ↔ x j = 0 := by
    intro j x
    constructor
    · intro hx; exact hx j (by simp)
    · intro hx k hk
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hk
      exact hk ▸ hx
  have hbot : (⨅ j, N j) = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [Submodule.mem_iInf] at hx
    exact Ideal.mem_bot.mpr (funext fun j => (hmem j x).mp (hx j))
  obtain ⟨s, hs⟩ := hfc BoolIndex.{u} N hbot
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
  have hmem' : (Pi.single k (1 : F2Witness.{u}) : PiBooleanWitness.{u}) ∈ ⨅ j ∈ s, N j := by
    refine Submodule.mem_iInf _ |>.mpr fun j => Submodule.mem_iInf _ |>.mpr fun hj => ?_
    refine (hmem j _).mpr ?_
    have : j ≠ k := fun h => hk (h ▸ hj)
    simp [this]
  rw [hs] at hmem'
  have := Ideal.mem_bot.mp hmem'
  have h1 : (Pi.single k (1 : F2Witness.{u}) : PiBooleanWitness.{u}) k = 0 := by
    rw [this]; rfl
  simp at h1

/-- **`MP_6` is FALSE for `P_78`** — the failure is in the finitely-cogenerated conjunct, not in
self-injectivity (`MP_6_P_80` is true). -/
@[dart_metaproperty]
theorem not_MP_6_P_78 : ¬ MP_6.{u} P_78 := by
  refine not_MP_6_of_booleanWitness P_78_f2Witness fun h => not_P_78_piBooleanWitness ?_
  exact P_78.well_defined piBooleanWitnessEquiv.symm h

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000078`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence pseudo-Frobenius (`P_78_f2Witness`).

**Reason**: `P_78 = P_80.left ∧ P_103.left` (self-injective + finitely cogenerated), and **both**
conjuncts fail for `R⟦X⟧`, for every nontrivial `R`:

* self-injectivity by `not_injective_powerSeries`
  (`DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`) — `X` is a non-unit non-zero-divisor, so
  `r(l X) = R⟦X⟧ ≠ X·R⟦X⟧` (Nicholson-Yousif, *Quasi-Frobenius Rings*, Lemma 5.1, p. 96);
* finite cogeneration by `not_P_103_powerSeries` (`P_103/MetaRefutations.lean`) — the family
  `Nₙ = R⟦X⟧·Xⁿ` has zero intersection but no finite subfamily does.

Classically a left PF ring has essential socle, and `socle R⟦X⟧ = ⊥`
(`socle_powerSeries_eq_bot`).  DART records `MP_12` false for `PROP_000078` for the same reasons
on `R[X]`. -/

end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_78`.**  DART-unrecorded.  Every stalk of the Boolean ring
`∏_ℕ 𝔽₂` is a field (`isField_localizationAtPrime_of_boolean`), and fields are pseudo-Frobenius
(semisimple, hence self-injective, and finitely cogenerated), but `∏_ℕ 𝔽₂` is not finitely
cogenerated (`not_P_78_piBooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_78 : ¬ MP_11.{u} P_78 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact ⟨Module.injective_of_isSemisimpleRing _ _, P_103_of_isField hK⟩)
    (fun h => not_P_78_piBooleanWitness (P_78.well_defined piBooleanWitnessEquiv.symm h))

end

end DartLean
