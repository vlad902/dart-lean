module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.RingProperties.P_79.LocalizationBooleanFinFPF
public import DartLean.Slop.Rings.R_100082.Properties
public import DartLean.Slop.Rings.R_100188.Def
public import DartLean.Slop.Rings.R_52.EvConstBooleanWitness
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Rings.R_139.P_generated
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.Henselian.Basic

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_79`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000079` (FPF) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_79` (`NakayamaCycle.P_79_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_79_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_79.{u} : ¬ MP_7.{u} P_79 :=
  R_217_cornerOf_nakA.not_MP_7 (P_79.ulift_iff.mpr NakayamaCycle.P_79_left_nakA)
    (fun h => not_P_79_left_R_217 (P_79.ulift_iff.mp h))

/-- `PROP_000079` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_79.{u} : ¬ MP_10.{u} P_79 :=
  R_100015.not_MP_10_of_R_25 (P_79.ulift_iff.mpr P_79_left_R_25)
    (fun h => R_100015.not_P_79_C (P_79.ulift_iff.mp h))

/-- `PROP_000079` (FPF) does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: `B = ∏_{ℕ × ℕ} 𝔽₂` is commutative self-injective, hence FPF (`T_344`), while its
localization at the cofinite indicators, `P(ℕ × ℕ)/fin`, has the faithful two-generated module
`T/(columns) × T/(transversals)` that is not a generator
(`DartLean/Slop/RingProperties/P_79/LocalizationBooleanFinFPF.lean`; Faith–Page, *FPF Ring Theory*, Thm. 3.9A). -/
@[dart_metaproperty]
theorem not_MP_9_P_79.{u} : ¬ MP_9.{u} P_79 :=
  fun h => LocBoolFin.not_P_79_T (h LocBoolFin.S LocBoolFin.P_79_B)

section

universe u

/-- **`MP_6` is FALSE for `PROP_000079` (FPF).**  The family `Rᵢ = Mat_{i+1}(𝔽₂)` consists of
simple Artinian, hence FPF, rings, but `∏ᵢ Rᵢ` is not left FPF: the module `∏ᵢ 𝔽₂^{i+1}` is
cyclic and faithful but not a generator, because every functional to the product ring is
coordinatewise of rank one, while a generator of arity `m` would need rank `≥ dm i` in every
coordinate.  The product is `R_100082`; see `not_P_79_left_R_100082`
(`DartLean/Slop/Rings/R_100082/Properties.lean`). -/
@[dart_metaproperty]
theorem not_MP_6_P_79 : ¬ MP_6.{u} P_79 := fun h =>
  not_P_79_left_R_100082.{u} (h (fun i => R_100082.Rg.{u} i) (fun i => R_100082.P_79_Rg i))

end

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  Witness `R_139 = T(ℤ/8, ℤ/8)`: quasi-Frobenius, hence FPF (`P_79_left_R_139`, via
`T_256`).  In `R_139[X]` and `R_139⟦X⟧` the ideal `(ε, X)` (`ε = (0, 1)`, `ε² = 0`,
`ann ε = εR`) is two-generated and faithful but every map `(ε, X) → S` lands in `(ε, X)`, so it is
not a generator (`DartLean/Slop/Rings/R_100188/Def.lean`).  Same argument as the `ℤ/4` sketch in
`Meta.lean`, with a DaRT ring as witness. -/

@[dart_metaproperty]
theorem not_MP_14_P_79.{u} : ¬ MP_14.{u} P_79 :=
  (show PowerSeriesOf (PowerSeries R_139) R_139 from ⟨RingEquiv.refl _⟩).not_MP_14
    (P_79.ulift_iff.mpr P_79_left_R_139)
    (fun h => R_100188.not_P_79_powerSeries_R_139 (P_79.ulift_iff.mp h))

section

universe u

/-- A field is FPF: a faithful module over it is a nonzero vector space, which maps onto the field
by a coordinate functional (the argument of `P_79_Fld`, for an arbitrary field). -/
theorem P_79_of_isField {K : Type u} [CommRing K] (hK : IsField K) : P_79.{u}.left K := by
  let := hK.toField
  intro M _ _ _ hfaith
  have hnt : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with hs | hn
    · exact absurd (hfaith.eq_of_smul_eq_smul (α := M) (fun m => Subsingleton.elim _ _))
        (zero_ne_one (α := K))
    · exact hn
  let b := Module.Basis.ofVectorSpace K M
  obtain ⟨idx⟩ := b.index_nonempty
  refine ⟨1, (b.coord idx) ∘ₗ LinearMap.proj 0, fun r => ⟨fun _ => r • b idx, ?_⟩⟩
  simp

/-- **`MP_11` ("is local") is FALSE for `P_79`.**  DART-unrecorded.  `EvConstBW` (eventually-constant
`𝔽₂`-sequences, DART's `R_52`) is Boolean, so every stalk is a field, hence FPF
(`P_79_of_isField`); but `R/oddZero × R/evenZero` is a finitely generated faithful module that is not
a generator: every map from its powers to `R` lands in the eventually-zero sequences
(`EvConstBW.not_P_79`). -/
@[dart_metaproperty]
theorem not_MP_11_P_79 : ¬ MP_11.{u} P_79.{u} :=
  not_MP_11_of_boolean_witness EvConstBW.boolean (fun hK => P_79_of_isField hK)
    EvConstBW.not_P_79

end

/-- **`MP_13` is FALSE for `PROP_000079` (FPF)**.  Same witness as `not_MP_9_P_79`:
`B = ∏_{ℕ × ℕ} 𝔽₂` is FPF (`T_344`), and its finite-support ideal `ker (B ↠ P(ℕ × ℕ)/fin)` is
idempotent (`B` is Boolean), so the completion of `B` at it *is* the quotient `P(ℕ × ℕ)/fin`, which is
not FPF (`LocBoolFin.not_P_79_T`: orthogonal column/transversal ideals that cannot be separated). -/
@[dart_metaproperty]
theorem not_MP_13_P_79.{u} : ¬ MP_13.{u} P_79 :=
  not_MP_13_of_surjective_ker_mul_self (algebraMap LocBoolFin.B.{u} LocBoolFin.T)
    LocBoolFin.algebraMap_surjective
    (Ideal.mul_self_eq_of_forall_exists_mul_eq _ fun x hx => ⟨x, hx, LocBoolFin.B_idem x⟩)
    LocBoolFin.P_79_B LocBoolFin.not_P_79_T

end DartLean
