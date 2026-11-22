module

public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibPRs.PR29533.RingTheory.CohenMacaulay.Maximal
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_117`

Hand-written `not_MP_<k>_P_117` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_117` -/

/-- **Cohen–Macaulayness is not a local property** — as formalized, and as classically defined.
DART-unrecorded (`METAPROP_000011` has no record for `PROP_000117`).

Structurally identical to `not_MP_11_P_116` (regular) and `not_MP_11_P_64` (Noetherian): DART's
`PROP_000117` is **Noetherian** *plus* "every localization at a prime is Cohen–Macaulay local".
The second conjunct is by construction stalk-local, so `MP_11` can never see it fail; the
*Noetherian* conjunct is not stalk-local, and `MP_11` supplies nothing to recover it.

Via the Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean
ring is a field (`isField_localizationAtPrime_of_boolean`), and a field is Cohen–Macaulay — it is
a local domain and a PID, hence `IsRegularLocalRing` (Mathlib instance), hence
`IsCohenMacaulayLocalRing` (`isCohenMacaulayLocalRing_of_isRegularLocalRing`, PR #29533), hence
`IsCohenMacaulayRing` (`IsCohenMacaulayRing.of_isCohenMacaulayLocalRing`, PR #26218).  So
`MP_11 P_117` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to satisfy `P_117` — but it is not even
Noetherian (`not_isNoetherianRing_booleanWitness`).

Independent cross-check: `BooleanWitness` is DART's own `RING_000057`, whose `properties.yaml`
records `has_on_left: false` for `PROP_000117`.

As with `P_116`, the stalk-local half alone
(`∀ 𝔭, IsCohenMacaulayLocalRing R_𝔭`, without the Noetherian hypothesis) **is** `MP_11`-true by
construction; it is exactly the Noetherian conjunct that breaks locality. -/
@[dart_metaproperty]
theorem not_MP_11_P_117 : ¬ MP_11 P_117 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
      exact ⟨inferInstance, inferInstance, IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K⟩)
    (fun h => by
      obtain ⟨_, hnoeth, _⟩ := h
      exact not_isNoetherianRing_booleanWitness hnoeth)

/-- A field is Cohen–Macaulay: it is a regular local ring, hence Cohen–Macaulay local, hence a
Cohen–Macaulay ring; and it is Noetherian. -/
theorem P_117_of_field (K : Type u) [Field K] : P_117.left K := by
  have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
  exact ⟨inferInstance, inferInstance, IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K⟩

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000117`).

`PROP_000117` carries an explicit `IsNoetherianRing` conjunct, and Noetherianity is not stable
under infinite products: every `𝔽₂` is Cohen–Macaulay, but `∏_ℕ 𝔽₂` is not Noetherian
(`not_isNoetherianRing_booleanWitness`).  Independent cross-check: `∏_ℕ 𝔽₂` is DART's
`RING_000057`, recorded `has_on_left: false` for `PROP_000117`. -/
@[dart_metaproperty]
theorem not_MP_6_P_117 : ¬ MP_6.{u} P_117 :=
  not_MP_6_of_booleanWitness (P_117_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.1

end DartLean
