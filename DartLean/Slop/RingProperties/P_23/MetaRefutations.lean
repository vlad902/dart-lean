module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiCentralIdempotent
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.Henselian.Basic
public import DartLean.Slop.Rings.R_100004.Def

@[expose] public section

/-! # Metaproperty refutations for `P_23`

Hand-written `not_MP_<k>_P_23` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

theorem P_23_qWitness : P_23 QWitness.{u} := by dsimp [P_23]; infer_instance

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000023`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `IsLocalRing` forces `Nontrivial`, so the zero
ring fails `P_23` and `MP_7 P_23` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_23 : ¬ MP_7 P_23 :=
  not_MP_7_of_requires_nontrivial (P := P_23)
    (fun {R} _ h => haveI : IsLocalRing R := h; inferInstance) P_23_qWitness

/-- **Localizations — REFUTED.**  DART-unrecorded (`METAPROP_000009` has no record
for `PROP_000023`).

**A localization of a local ring need not be local.**  `MP_9` quantifies over an *arbitrary*
submonoid `S`, not over complements of primes; `Localization.AtPrime` of a local ring is of course
local again (and that is `MP_11`'s setting), but nothing forces the primes of `R` missing `S` to
have a unique maximal element.

*Witness* (`DartLean/Slop/Rings/R_100004/Def.lean`, formalized): `R = R_100004 = A ×_{A/𝔪} A`
for `A = k⟦x⟧`, `k = ULift ℚ` — i.e. `{(a, b) ∈ A × A : a ≡ b mod 𝔪}`, isomorphic to
`k⟦x, y⟧/(xy)`, two branches glued at the closed point.  `R` is local
(`instIsLocalRingGluedPair`: an element is a unit iff its first coordinate is, and those non-units
are closed under addition because `𝔪` is an ideal).  Take `S = powers of the diagonal (x, x)`.
Then `0 ∉ S` (as `A` is a domain and `x ≠ 0`), so `Localization S` is nontrivial, and
`e = (x, 0)/(x, x)` satisfies `e² = e`, `e ≠ 0`, `e ≠ 1`: the localization is `k((x)) × k((x))`.
A local ring has no nontrivial idempotents
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`), so `Localization S` is not local.

The same failure occurs for *regular* local rings — `R = k⟦x, y⟧`, `S = {xⁿ}`, where
`R[1/x]` has the infinitely many maximal ideals `(y - xⁿ)` — so the refutation is not an artifact
of the non-domain witness used here; see `not_MP_9_P_115` in `P_115/MetaRefutations.lean`.  Standard
commutative algebra (Atiyah–Macdonald Ch. 3, prime correspondence for `S⁻¹R`). -/
@[dart_metaproperty]
theorem not_MP_9_P_23 : ¬ MP_9.{u} P_23 := by
  intro h
  dsimp [MP_9, P_23, RingProperty.left] at h
  obtain ⟨S, hnt, e, hidem, he0, he1⟩ := R_100004.localization_nontrivial_idempotent.{u}
  have := hnt
  have : IsLocalRing (Localization S) := h S inferInstance
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1
  · exact he0 h0
  · exact he1 h1

/-! ### `MP_11` (locality) is **FALSE** for `P_23` -/

/-- **Being local is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000023`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a local ring, but a Boolean
local ring is a field (`isField_of_boolean_of_isLocalRing`), so `BooleanWitness` — which has zero
divisors — is not local (`not_isLocalRing_booleanWitness`).

The name is a pun, but the content is not: `MP_11` ("is a local property") is *not* about local
rings, and `Spec (∏_ℕ 𝔽₂)` is the Stone–Čech compactification `βℕ`, very far from a point.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_23 : ¬ MP_11 P_23 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ not_isLocalRing_booleanWitness
  intro K _ hK
  let _ : Field K := hK.toField
  exact (inferInstance : IsLocalRing K)

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_23` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000023`).

A local ring has only the idempotents `0` and `1`
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`), while a product of two nontrivial rings has the
coordinate idempotent `e = (1, 0)`.  Witness: `PiPairWitness = ℚ × ℚ`, a product of two fields,
each of which is local.  Concretely `ℚ × ℚ` has the two distinct maximal ideals `0 × ℚ` and
`ℚ × 0`.

Contrast `MP_4_P_23` (quotients of local rings are local, already proved above): locality survives
every quotient but no nontrivial product. -/
@[dart_metaproperty]
theorem not_MP_5_P_23 : ¬ MP_5.{u} P_23 :=
  not_MP_5_of_qWitness_pair P_23_qWitness not_isLocalRing_piPairWitness

end

end DartLean
