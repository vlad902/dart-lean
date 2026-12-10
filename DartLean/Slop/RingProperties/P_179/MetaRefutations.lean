module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.P_179
public import DartLean.Slop.Rings.R_100214.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import Mathlib.Algebra.Field.ULift

@[expose] public section

/-! # Refutations of metaproperties of `P_179` (mininjective)

All three witnesses are the ones used for `P_107` (simple-injective,
`DartLean/Slop/RingProperties/P_107/MetaRefutations.lean`): the "good" ring is simple-injective,
hence mininjective (`MinInjKasch.P_179_left_of_P_107`), and the "bad" ring fails mininjectivity
for the same reason it fails simple-injectivity (`not_P_179_left_of_socle_pair`). -/

open TrivSqZeroExt

namespace DartLean

/-- **Two-dimensional socle**: if `ann x = ann y` is maximal and `y ∉ R x` in a commutative ring,
then `R x` is a minimal ideal with `l(x) ⊆ l(y)` but `y ∉ x R`, so `R` is not mininjective. -/
theorem not_P_179_left_of_socle_pair {L : Type*} [CommRing L] (x y : L)
    (hann : ∀ a : L, a * x = 0 ↔ a * y = 0)
    (hmax : (Ideal.torsionOf L L y).IsMaximal)
    (hne : ∀ c : L, c * x ≠ y) : ¬ P_179.left L := by
  intro h
  have heq : Ideal.torsionOf L L x = Ideal.torsionOf L L y := by
    ext a
    simp only [Ideal.mem_torsionOf_iff, smul_eq_mul, hann]
  have : IsSimpleModule L (L ⧸ Ideal.torsionOf L L x) :=
    isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp (heq ▸ hmax))
  have hs : IsSimpleModule L (Submodule.span L {x}) :=
    IsSimpleModule.congr (Ideal.quotTorsionOfEquivSpanSingleton L L x).symm
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 h x y (isSimpleModule_iff_isAtom.mp hs)
    fun a ha => (hann a).mp ha
  exact hne c (by rw [hc, mul_comm])

/-- **`ℚ ⋉ ℚ²` (the localization of `ℤ ⋉ ℤ²` at `ℤ ∖ 0`) is not mininjective**
(two-dimensional socle). -/
theorem R_100214.LocSocleFree.not_P_179_left_L : ¬ P_179.left L :=
  not_P_179_left_of_socle_pair x y hann hmax hne

/-- **`K ⋉ K²` is not mininjective** (two-dimensional socle `0 ⋉ K²`). -/
theorem R_100214.IdealizationIdem.not_P_179_L (K : Type*) [Field K] :
    ¬ P_179.left (L K) := by
  have hx : ∀ a : L K, a * inr (1, 0) = inr (a.fst, 0) := fun a => by ext <;> simp
  have hy : ∀ a : L K, a * inr (0, 1) = inr (0, a.fst) := fun a => by ext <;> simp
  refine not_P_179_left_of_socle_pair (inr (1, 0)) (inr (0, 1)) (fun a => ?_) ?_ (fun c h => ?_)
  · rw [hx, hy]
    constructor
    · intro h; have := congrArg (fun z : L K => z.snd.1) h
      simp only [snd_inr, snd_zero, Prod.fst_zero] at this
      rw [this]; exact inr_zero _
    · intro h; have := congrArg (fun z : L K => z.snd.2) h
      simp only [snd_inr, snd_zero, Prod.snd_zero] at this
      rw [this]; exact inr_zero _
  · have : Ideal.torsionOf (L K) (L K) (inr (0, 1)) =
        RingHom.ker (fstHom K K (K × K)).toRingHom := by
      ext a
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul, hy, RingHom.mem_ker]
      constructor
      · intro h; simpa using congrArg (fun z : L K => z.snd.2) h
      · intro h; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply] at h
        rw [h]; exact inr_zero _
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective _ fun k => ⟨inl k, by simp⟩
  · rw [hx] at h
    simpa using congrArg (fun z : L K => z.snd.2) h

/-- `PROP_000179` (mininjective) is **not** preserved by corner rings `eRe` (`METAPROP_000007`,
no fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence
simple-injective, hence mininjective, while its corner at the non-full idempotent `e = e₁ + e₂` is
`T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which is not (`not_P_179_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_179.{u} : ¬ MP_7.{u} P_179 :=
  R_217_cornerOf_nakA.not_MP_7
    (P_179.ulift_iff.mpr (MinInjKasch.P_179_left_of_P_107 NakayamaCycle.P_107_left_nakA))
    (fun h => not_P_179_left_R_217 (P_179.ulift_iff.mp h))

/-- `PROP_000179` (mininjective) is **not** preserved by localization (`METAPROP_000009`):
`ℤ ⋉ ℤ²` has no simple ideals, so it is mininjective vacuously, while its localization at
`ℤ ∖ 0`, i.e. `ℚ ⋉ ℚ²` (local, `𝔪² = 0`, two-dimensional socle), is not.
See `DartLean/Slop/Rings/R_100214/LocalizationSocleFree.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_179.{u} : ¬ MP_9.{u} P_179 :=
  R_100214.LocSocleFree.localizationOf.not_MP_9
    (P_179.ulift_iff.{0, u}.mpr
      (MinInjKasch.P_179_left_of_P_107 R_100214.LocSocleFree.P_107_left_SF))
    (fun h => R_100214.LocSocleFree.not_P_179_left_L (P_179.ulift_iff.{0, u}.mp h))

/-- `PROP_000179` (mininjective) is **not** preserved by adic completion (`METAPROP_000013`):
`K[ℚ≥0] ⋉ K[ℚ≥0]²` has no simple ideals (so is mininjective vacuously); its completion along
the idempotent ideal `J ⋉ J²` is `K ⋉ K²` (two-dimensional socle), which is not mininjective.
See `DartLean/Slop/Rings/R_100214/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_179.{u} : ¬ MP_13.{u} P_179 :=
  not_MP_13_of_surjective_ker_mul_self (R_100214.IdealizationIdem.Φ (ULift.{u} ℚ))
    (R_100214.IdealizationIdem.Φ_surjective _) R_100214.IdealizationIdem.ker_mul_self
    (MinInjKasch.P_179_left_of_P_107 (R_100214.IdealizationIdem.P_107_R _))
    (R_100214.IdealizationIdem.not_P_179_L _)

end DartLean
