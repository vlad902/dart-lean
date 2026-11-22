module

public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_121`

Hand-written `not_MP_<k>_P_121` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_121` -/

/-- **Gorensteinness is not a local property** — as formalized, and as classically defined.
DART-unrecorded (`METAPROP_000011` has no record for `PROP_000121`).

Same shape as `not_MP_11_P_116` (regular) and `not_MP_11_P_117` (Cohen–Macaulay): DART's
`PROP_000121` is **Noetherian** *plus* "every localization at a prime is Gorenstein local".  The
second conjunct is stalk-local by construction, so `MP_11` cannot see it fail; the *Noetherian*
conjunct is not, and `MP_11` supplies nothing to recover it.

Via the Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean
ring is a field (`isField_localizationAtPrime_of_boolean`), and a field is Gorenstein — it is a
local domain and a PID, hence `IsRegularLocalRing` (Mathlib instance), hence
`IsGorensteinLocalRing` (`IsRegularLocalRing.isGorensteinLocalRing`, PR #46236; classically Bass,
*On the ubiquity of Gorenstein rings*, §1: a regular local ring has finite global dimension, so
finite self-injective dimension), hence `IsGorensteinRing`
(`IsGorensteinRing.of_isGorensteinLocalRing`, PR #32035).  So `MP_11 P_121` would force
`BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to satisfy `P_121` — but it is not even Noetherian
(`not_isNoetherianRing_booleanWitness`).

Independent cross-check: `BooleanWitness` is DART's own `RING_000057`, whose `properties.yaml`
records `has_on_left: false` for `PROP_000121`. -/
@[dart_metaproperty]
theorem not_MP_11_P_121 : ¬ MP_11 P_121 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      have : IsGorensteinLocalRing K := IsRegularLocalRing.isGorensteinLocalRing K
      exact ⟨inferInstance, inferInstance, IsGorensteinRing.of_isGorensteinLocalRing K⟩)
    (fun h => by
      obtain ⟨_, hnoeth, _⟩ := h
      exact not_isNoetherianRing_booleanWitness hnoeth)

/-- A field is Gorenstein: it is a regular local ring, hence Gorenstein local
(`IsRegularLocalRing.isGorensteinLocalRing`), hence a Gorenstein ring; and it is Noetherian. -/
theorem P_121_of_field (K : Type u) [Field K] : P_121.left K := by
  have : IsGorensteinLocalRing K := IsRegularLocalRing.isGorensteinLocalRing K
  exact ⟨inferInstance, inferInstance, IsGorensteinRing.of_isGorensteinLocalRing K⟩

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000121`).

`PROP_000121` carries an explicit `IsNoetherianRing` conjunct, and Noetherianity is not stable
under infinite products: every `𝔽₂` is Gorenstein, but `∏_ℕ 𝔽₂` is not Noetherian
(`not_isNoetherianRing_booleanWitness`).  Independent cross-check: `∏_ℕ 𝔽₂` is DART's
`RING_000057`, recorded `has_on_left: false` for `PROP_000121`. -/
@[dart_metaproperty]
theorem not_MP_6_P_121 : ¬ MP_6.{u} P_121 :=
  not_MP_6_of_booleanWitness (P_121_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.1

end DartLean
