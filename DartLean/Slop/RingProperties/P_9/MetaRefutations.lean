module

public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- `QWitness = ULift ℚ`, a field, is a prime ring: `a * r * b = 0` for all `r` forces
(take `r = 1`) `a * b = 0`, and a field has no zero divisors. -/
theorem P_9_qWitness.{u} : P_9 QWitness.{u} := by
  intro a b hab
  have h1 : a * b = 0 := by simpa using hab 1
  exact mul_eq_zero.mp h1

/-- The coordinate idempotent `e = pairIdem` of `PiPairWitness = ℚ × ℚ` witnesses failure of
primeness: `e * r * (1 - e) = 0` for *every* `r` (by centrality of `e` and `e * (1 - e) = 0`),
yet `e ≠ 0` and `1 - e ≠ 0`. -/
theorem not_P_9_piPairWitness.{u} : ¬ P_9 PiPairWitness.{u} := by
  intro h
  have key : ∀ r : PiPairWitness.{u}, pairIdem.{u} * r * (1 - pairIdem.{u}) = 0 := by
    intro r
    rw [pairIdem_central r, mul_assoc, mul_sub, mul_one, pairIdem_isIdempotentElem.eq, sub_self,
      mul_zero]
  rcases h pairIdem.{u} (1 - pairIdem.{u}) key with hc | hc
  · exact pairIdem_ne_zero hc
  · exact pairIdem_ne_one (sub_eq_zero.mp hc).symm

/-- DaRT: `PROP_000009` (prime ring) is not stable under finite products (`METAPROP_000005`),
witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite product of fields:
each factor is prime but the product is not. `QWitness × QWitness` (`ℚ × ℚ`) is the same
argument, universe-polymorphically. DaRT does not record `METAPROP_000006` for `PROP_000009`
(only `MP_5`). -/
@[dart_metaproperty]
theorem not_MP_5_P_9.{u} : ¬ MP_5.{u} P_9 :=
  not_MP_5_of_qWitness_pair P_9_qWitness not_P_9_piPairWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_9` -/

/-- **Being a prime ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000009`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A field is prime (`a * 1 * b = 0` forces
`a = 0` or `b = 0`), but in the commutative ring `BooleanWitness` the coordinate idempotents give
`e₀ * r * e₁ = r * (e₀ * e₁) = 0` for every `r`, with `e₀ ≠ 0 ≠ e₁`.

Same phenomenon as `PROP_000008`: primeness is irreducibility of `Spec R`, invisible to stalks.
Contrast `MP_11_P_11` (*semi*primeness = reducedness, which **is** local).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_9 : ¬ MP_11 P_9 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK a b hab
    let _ : Field K := hK.toField
    have h1 : a * b = 0 := by simpa using hab 1
    exact mul_eq_zero.mp h1
  · intro h
    rcases h (booleanWitnessIdem 0) (booleanWitnessIdem 1) (fun r => by
      rw [mul_comm (booleanWitnessIdem 0) r, mul_assoc,
        booleanWitnessIdem_mul_eq_zero (by decide), mul_zero]) with h0 | h1
    · exact booleanWitnessIdem_ne_zero 0 h0
    · exact booleanWitnessIdem_ne_zero 1 h1

/-! ### `MP_13` (adic completion) is **FALSE** for `P_9` -/

end DartLean
