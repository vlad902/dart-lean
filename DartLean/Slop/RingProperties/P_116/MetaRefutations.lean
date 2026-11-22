module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Localization.FieldPrimeLocalization
public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Hand-written refutations for `P_116` -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_116` -/

/-- **Regularity is not a local property** — as formalized, and as classically defined.
DART-unrecorded (`METAPROP_000011` has no record for `PROP_000116`).

This is the sharpest illustration of what `MP_11` does *not* say.  Mathlib's `IsRegularRing`
(= DART's, = the classical one) is **Noetherian** *plus* "every localization at a prime is a
regular local ring".  The second conjunct is by construction stalk-local; the *Noetherian*
conjunct is not, and `MP_11` supplies nothing to recover it.

Concretely, via the Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a
Boolean ring is a field (`isField_localizationAtPrime_of_boolean`), and a field is a regular ring,
so `MP_11 P_116` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to be regular — but it is not even
Noetherian (`not_isNoetherianRing_booleanWitness`).

In sharper form: "*regular* = *Noetherian* + *locally
regular*" is exactly the decomposition that makes `MP_11` fail; the stalk-local half alone
(`∀ 𝔭, IsRegularLocalRing R_𝔭`, sometimes called *locally regular* or *absolutely flat regular*)
**is** local by construction and would be a `METAPROP_000011`-true property if DART carried it. -/
@[dart_metaproperty]
theorem not_MP_11_P_116 : ¬ MP_11 P_116 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact ⟨inferInstance, inferInstance⟩)
    (fun h => by
      obtain ⟨_, hreg⟩ := h
      exact not_isNoetherianRing_booleanWitness inferInstance)

/-- A field is a regular ring: its only prime is `⊥`, and `K_⊥ ≃+* K` is a field, hence regular
local of dimension `0`. -/
theorem P_116_of_field (K : Type u) [Field K] : P_116.left K := by
  refine ⟨inferInstance, ?_⟩
  change IsRegularRing K
  rw [isRegularRing_iff]
  intro p hp
  let : Field (Localization.AtPrime p) := Field.localizationAtPrimeField K p
  infer_instance

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000116`).

`IsRegularRing` bundles `IsNoetherianRing`, and Noetherianity is exactly what an *infinite*
product destroys: every `𝔽₂` is a regular ring, but `∏_ℕ 𝔽₂` is not Noetherian
(`not_isNoetherianRing_booleanWitness`).  So the failure is the standard chain-condition one and
needs none of the ultraproduct subtleties that govern the rest of this family. -/
@[dart_metaproperty]
theorem not_MP_6_P_116 : ¬ MP_6.{u} P_116 :=
  not_MP_6_of_booleanWitness (P_116_of_field _) fun ⟨hc, hreg⟩ => by
    let : CommRing BooleanWitness.{u} := IsMulCommutative.instCommRing
    have := hreg
    exact not_isNoetherianRing_booleanWitness inferInstance

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000116`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000116` ("regular") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_116.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence a regular ring), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

end DartLean
