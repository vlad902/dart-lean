module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_100004.Def

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_37`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `QWitness = ULift ℚ`, a field, has no nontrivial idempotents: `e * (e - 1) = 0` and a field
has no zero divisors. -/
theorem P_37_qWitness.{u} : P_37 QWitness.{u} := by
  intro e he
  have h2 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- The coordinate idempotent `pairIdem` of `PiPairWitness = ℚ × ℚ` is itself a nontrivial
idempotent, directly violating `P_37`. -/
theorem not_P_37_piPairWitness.{u} : ¬ P_37 PiPairWitness.{u} := fun h =>
  (h pairIdem.{u} pairIdem_isIdempotentElem).elim pairIdem_ne_zero pairIdem_ne_one

/-- DaRT: `PROP_000037` (no nontrivial idempotents) is not stable under finite products
(`METAPROP_000005`), witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor has no nontrivial idempotents but the product's coordinate
idempotent is one. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument,
universe-polymorphically. DaRT does not record `METAPROP_000006` for `PROP_000037` (only
`MP_5`). -/
@[dart_metaproperty]
theorem not_MP_5_P_37.{u} : ¬ MP_5.{u} P_37 :=
  not_MP_5_of_qWitness_pair P_37_qWitness not_P_37_piPairWitness

/-- DaRT-unrecorded: `PROP_000037` (no nontrivial idempotents) does not satisfy `METAPROP_000009`
(localization).  Witness `R_100004 = k⟦x⟧ ×_k k⟦x⟧ ≅ k⟦x, y⟧/(xy)`, a *local* ring (so its
only idempotents are `0`, `1`), whose localization at the powers of the diagonal `(x, x)` is
`k((x)) × k((x))`, carrying the idempotent `(1, 0)`
(`R_100004.localization_nontrivial_idempotent`, `DartLean/Slop/Rings/R_100004/Def.lean`). -/
@[dart_metaproperty]
theorem not_MP_9_P_37.{u} : ¬ MP_9.{u} P_37 := by
  intro h
  obtain ⟨S, hnt, e, hidem, he0, he1⟩ := R_100004.localization_nontrivial_idempotent.{u}
  have hR : P_37.left R_100004.{u} := fun f hf =>
    IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf
  rcases h S hR e hidem with h0 | h1
  · exact he0 h0
  · exact he1 h1

/-! ### `MP_11` (locality) is **FALSE** for `P_37` -/

/-- **Having only trivial idempotents is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000037`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  In a field the only idempotents are `0`
and `1` (`IsIdempotentElem.iff_eq_zero_or_one`), but `BooleanWitness` is *all* idempotents: the
coordinate idempotent `e₀ = Pi.single 0 1` is neither `0` nor `1`.

This is the sharpest structural instance in the column: "connected" (`Spec R` connected) is a
global topological condition, and `Spec (∏_ℕ 𝔽₂) = βℕ` is totally disconnected while every stalk
is a point.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_37 : ¬ MP_11 P_37 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK e he
    let _ : Field K := hK.toField
    exact IsIdempotentElem.iff_eq_zero_or_one.mp he
  · intro h
    rcases h _ (booleanWitnessIdem_isIdempotentElem 0) with h0 | h1
    · exact booleanWitnessIdem_ne_zero 0 h0
    · exact booleanWitnessIdem_ne_one 0 h1

/-! ### `MP_13` (adic completion) is **FALSE** for `P_37` -/

end DartLean
