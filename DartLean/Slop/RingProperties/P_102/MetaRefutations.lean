module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Idealization.LocalizationMatlisIdealization
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_84.P_generated
public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.Slop.RingTheorems.T_202
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_102`

`P_102` has a second (module/index) universe parameter; the metaproperty is refuted at the
diagonal instance `P_102.{u}`, where `P_102.ulift_iff` applies. -/

namespace DartLean

/-- `PROP_000102` (cogenerator ring) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_102` (`NakayamaCycle.P_102_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_102_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_102.{u} : ¬ MP_7.{u} P_102.{u} :=
  R_217_cornerOf_nakA.not_MP_7 (P_102.ulift_iff.mpr NakayamaCycle.P_102_left_nakA)
    (fun h => not_P_102_left_R_217 (P_102.ulift_iff.mp h))

/-- `PROP_000102` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_102.{u} : ¬ MP_10.{u} P_102.{u} :=
  R_100015.not_MP_10_of_R_25 (P_102.ulift_iff.mpr P_102_left_R_25)
    (fun h => R_100015.not_P_102_C (P_102.ulift_iff.mp h))

/-- `PROP_000102` does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: the Nagata idealization `R = ℚ⟦x⟧⟦y⟧ ⋉ E(ℚ)` of the injective hull of the residue field
(`DartLean/Slop/Idealization/LocalizationMatlisIdealization.lean`) is self-injective with a minimum nonzero
ideal, hence pseudo-Frobenius, while `R[1/(x, 0)] ≅ ℚ⟦x⟧⟦y⟧[1/x]` is a domain that is not a
field. -/
@[dart_metaproperty]
theorem not_MP_9_P_102.{u} : ¬ MP_9.{u} P_102.{u} :=
  (LocMatlis.localizationOf (K := ℚ)).not_MP_9 (P_102.ulift_iff.mpr LocMatlis.P_102_MR)
    (fun h => LocMatlis.not_P_102_TL (P_102.ulift_iff.mp h))

section

universe u
open Corner

/-- **Every division ring is a cogenerator ring.**  A module over a division ring has a basis, and
a nonzero vector has a nonzero coordinate; the corresponding coordinate functional works. -/
theorem P_102_of_divisionRing {K : Type u} [DivisionRing K] : P_102.{u}.left K := by
  intro M _ _ m hm
  classical
  set b := Module.Basis.ofVectorSpace K M with hb
  have hrepr : b.repr m ≠ 0 := fun h => hm (by
    have := congrArg b.repr.symm h
    simpa using this)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, by simpa using hi⟩

/-- **`∏_ℕ 𝔽₂` is not a left cogenerator ring**: the nonzero module `B ⧸ (⊕_ℕ 𝔽₂)` admits no
nonzero functional to `B`, since every coordinate idempotent kills the class of `1`. -/
theorem not_P_102_piBooleanWitness : ¬ P_102.{u}.left PiBooleanWitness.{u} := by
  classical
  intro h
  set B := PiBooleanWitness.{u}
  set I : Ideal B := PiSocle.finsuppIdeal with hI
  -- `1` is not finitely supported, so its class is nonzero.
  have hone : (1 : B) ∉ I := by
    intro hmem
    have hsupp : {j : BoolIndex.{u} | (1 : B) j ≠ 0} = Set.univ := by
      ext j; simp [show (1 : B) j = 1 from rfl]
    have hfin : (Set.univ : Set BoolIndex.{u}).Finite := hsupp ▸ hmem
    have hinf : (Set.univ : Set BoolIndex.{u}).Infinite := Set.infinite_univ
    exact hinf hfin
  obtain ⟨f, hf⟩ := h (B ⧸ I) (Submodule.Quotient.mk 1)
    (fun hc => hone ((Submodule.Quotient.mk_eq_zero _).mp hc))
  -- Every coordinate idempotent kills the class of `1`, hence kills `f` of it.
  refine hf (funext fun j => ?_)
  have hsingle : (Pi.single j (1 : F2Witness.{u}) : B) ∈ I := by
    refine Set.Finite.subset (Set.finite_singleton j) fun k hk => ?_
    by_contra hne
    exact hk (by simp [Pi.single_eq_of_ne hne])
  have hkill : (Pi.single j (1 : F2Witness.{u}) : B) •
      (Submodule.Quotient.mk 1 : B ⧸ I) = 0 := by
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using hsingle)
  have := congrArg f hkill
  rw [map_smul, map_zero] at this
  have hj := congrFun this j
  simpa using hj

/-- **`MP_6` is FALSE for `P_102`**: every `𝔽₂` is a cogenerator ring, but `∏_ℕ 𝔽₂` is not. -/
@[dart_metaproperty]
theorem not_MP_6_P_102 : ¬ MP_6.{u} P_102.{u} := by
  intro h
  dsimp [MP_6] at h
  exact not_P_102_piBooleanWitness
    (h (fun _ : BoolIndex.{u} => F2Witness.{u}) (fun _ => P_102_of_divisionRing))

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

/-- **A ring with no minimal left ideal is not a left cogenerator ring** (as long as it is
nontrivial).  Reusable: this is the general bridge from "no simple left ideal" to "not a
cogenerator", and applies verbatim to `R[X]` and `R⟦X⟧`
(`DartLean/Slop/Polynomial/PolynomialPowerSeriesSocle.lean`).

Proof: pick a maximal left ideal `𝔪` (Krull, `Ideal.exists_maximal`); `S ⧸ 𝔪` is a simple module
and `1 ∉ 𝔪`, so the cogenerator property produces `f : S ⧸ 𝔪 →ₗ[S] S` not killing the class of
`1`.  As `S ⧸ 𝔪` is simple, `ker f` is `⊥` or `⊤`, and `f (mk 1) ≠ 0` rules out `⊤`; hence `f` is
injective and `range f` is a simple left ideal of `S` — which was assumed not to exist.

Anderson–Fuller, *Rings and Categories of Modules*, §18: a cogenerator must contain a copy of
every simple module, so a cogenerator ring has an essential (in particular nonzero) socle. -/
theorem not_cogenerator_of_no_simple_ideal {S : Type u} [Ring S] [Nontrivial S]
    (hno : ∀ I : Ideal S, ¬ IsSimpleModule S I) :
    ¬ (∀ (M : Type u) [AddCommGroup M] [Module S M] (m : M), m ≠ 0 →
        ∃ f : M →ₗ[S] S, f m ≠ 0) := by
  intro hcog
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal S
  have hsimple : IsSimpleModule S (S ⧸ 𝔪) := isSimpleModule_iff_isCoatom.2 h𝔪.out
  have hne : (Submodule.Quotient.mk 1 : S ⧸ 𝔪) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact fun hc => h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hc isUnit_one)
  obtain ⟨f, hf⟩ := hcog (S ⧸ 𝔪) _ hne
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exact absurd (by rw [← LinearMap.mem_ker (f := f), h]; trivial) hf
  exact hno (LinearMap.range f) (IsSimpleModule.congr (LinearEquiv.ofInjective f hinj).symm)

end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_102`.**  DART-unrecorded.  Every stalk of `∏_ℕ 𝔽₂` is a
field, hence a cogenerator ring (`P_102_of_divisionRing`), but `∏_ℕ 𝔽₂` is not
(`not_P_102_piBooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_102 : ¬ MP_11.{u} P_102.{u} :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by let := hK.toField; exact P_102_of_divisionRing)
    (fun h => not_P_102_piBooleanWitness (P_102.well_defined piBooleanWitnessEquiv.symm h))

end

end DartLean
