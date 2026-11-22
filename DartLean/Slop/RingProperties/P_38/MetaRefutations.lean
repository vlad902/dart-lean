module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Rings.R_100012.PathAlgebraA3Witness
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiCentralIdempotent
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_100004.Def

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_38`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `MP_7` (arbitrary corners) fails for `P_38`. DART-unrecorded. Witness: the path algebra
`𝔽₂Q` of the connected quiver `1 → 2 ← 3` is directly irreducible, but its non-full corner
`(e₁ + e₃)𝔽₂Q(e₁ + e₃) ≅ 𝔽₂ × 𝔽₂` is not (`DartLean/Slop/Rings/R_100012/PathAlgebraA3Witness.lean`). -/
@[dart_metaproperty]
theorem not_MP_7_P_38.{u} : ¬ MP_7.{u} P_38 :=
  PathAlgebraA3Witness.cornerOf.not_MP_7 (P_38.ulift_iff.mpr PathAlgebraA3Witness.P_38_A)
    (fun h => PathAlgebraA3Witness.not_P_38_corner (P_38.ulift_iff.mp h))

section

universe u

/-- **Localizations — REFUTED.**  DART-unrecorded (`METAPROP_000009` has no record
for `PROP_000038`).

**A localization of a connected ring need not be connected.**  Geometrically: `Spec R` connected
says nothing about the open/pro-open subscheme `Spec S⁻¹R`.  The standard picture is
`R = k[x, y]/(xy)`, two lines meeting at the origin — connected — with `x + y` inverted: on the
complement of the origin the two lines fall apart, and `e = x/(x + y)` is an idempotent
(`e² = e` because `x²(x+y) = x(x+y)²` once `xy = 0`), with complement `y/(x + y) ≠ 0`.

*Witness* (`DartLean/Slop/Rings/R_100004/Def.lean`, formalized): the completed form of that
picture, `R = R_100004 = A ×_{A/𝔪} A = {(a, b) ∈ A × A : a ≡ b mod 𝔪}` for `A = k⟦x⟧`,
`k = ULift ℚ`, which is `k⟦x, y⟧/(xy)`.  `R` is *local*
(`instIsLocalRingGluedPair`), hence certainly directly irreducible: a local ring has no nontrivial
idempotents (`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`), and in a commutative ring every
idempotent is central, so `P_38.left R` holds.  Inverting the diagonal `π = (x, x)` — the image of
`x + y` under `k⟦x, y⟧/(xy) ≃ R` — gives `Localization S = k((x)) × k((x))` with the nontrivial
central idempotent `e = (x, 0)/(x, x)`.  `0 ∉ S` because `A` is a domain and `x ≠ 0`, so the
`Nontrivial (Localization S)` side condition of `MP_9` is genuinely satisfied.

Note this is a *strictly stronger* failure than the one for `P_23`
(`not_MP_9_P_23`): it is not merely that a second maximal ideal appears, but that `Spec` of the
localization is disconnected. -/
@[dart_metaproperty]
theorem not_MP_9_P_38 : ¬ MP_9.{u} P_38 := by
  intro h
  dsimp [MP_9, P_38, RingProperty.left] at h
  obtain ⟨S, hnt, e, hidem, he0, he1⟩ := R_100004.localization_nontrivial_idempotent.{u}
  have := hnt
  have hR : ∀ f : R_100004.{u}, IsIdempotentElem f → (∀ x, f * x = x * f) → f = 0 ∨ f = 1 :=
    fun f hf _ => IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf
  rcases h S hR e hidem (fun x => mul_comm e x) with h0 | h1
  · exact he0 h0
  · exact he1 h1

/-! ### `MP_11` (locality) is **FALSE** for `P_38` -/

/-- **Having only trivial *central* idempotents is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000038`).

Identical to `not_MP_11_P_37`, since the witness `BooleanWitness` is commutative and so every
idempotent is central: The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A field has only the
idempotents `0`, `1`; `BooleanWitness` has `e₀ = Pi.single 0 1`.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_38 : ¬ MP_11 P_38 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK e he _
    let _ : Field K := hK.toField
    exact IsIdempotentElem.iff_eq_zero_or_one.mp he
  · intro h
    rcases h _ (booleanWitnessIdem_isIdempotentElem 0) (fun x => mul_comm _ _) with h0 | h1
    · exact booleanWitnessIdem_ne_zero 0 h0
    · exact booleanWitnessIdem_ne_one 0 h1

/-- A field is directly irreducible: it has no idempotents at all besides `0` and `1`, let alone
central ones. -/
theorem P_38_qWitness : P_38 QWitness.{u} :=
  fun _ he _ => IsIdempotentElem.iff_eq_zero_or_one.mp he

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_38` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000038`).

This is the most direct member of the family: `P_38` *is* "the only central idempotents are `0`
and `1`", and a product of two nontrivial rings literally exhibits a third one, the coordinate
idempotent `pairIdem = (1, 0)` (`pairIdem_isIdempotentElem`, `pairIdem_central`,
`pairIdem_ne_zero`, `pairIdem_ne_one`).  Witness: `PiPairWitness = ℚ × ℚ`, both factors fields
and so directly irreducible.

Direct irreducibility is exactly the obstruction to decomposing a ring as a product, so its
failure under products is definitional rather than accidental — which is why the same witness
refutes `MP_5` for the whole `P_4`/`P_23`/`P_29`/`P_30`/`P_178` family through
`DartLean/Slop/Products/PiCentralIdempotent.lean`. -/
@[dart_metaproperty]
theorem not_MP_5_P_38 : ¬ MP_5.{u} P_38 := by
  refine not_MP_5_of_qWitness_pair P_38_qWitness fun h => ?_
  rcases h pairIdem pairIdem_isIdempotentElem pairIdem_central with h0 | h1
  · exact pairIdem_ne_zero h0
  · exact pairIdem_ne_one h1

end

/-! ### `MP_13` (adic completion) is **FALSE** for `P_38` -/

end DartLean
