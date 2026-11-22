module

public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.RingProperties.P_5.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000005` (semisimple) is not stable under arbitrary products
(`METAPROP_000006`), witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: every field is semisimple
(`IsSimpleModule R R → IsSemisimpleModule R R`), but a semisimple ring is Artinian
(Wedderburn–Artin), and `BooleanWitness` is not (`not_isArtinianRing_booleanWitness`). Same
mechanism as `not_MP_11_P_5` (`DartLean/Slop/RingProperties/P_5/Meta.lean`). DART records `MP_5`
(finite products) **true** for `PROP_000005` (`MP_5_P_5`), so the finite-product bridge does not
apply; this genuinely needs the infinite witness. -/
@[dart_metaproperty]
theorem not_MP_6_P_5.{u} : ¬ MP_6.{u} P_5 :=
  not_MP_6_of_booleanWitness (P := P_5) (inferInstance : IsSemisimpleRing F2Witness.{u})
    (fun h => by
      have hss : IsSemisimpleRing BooleanWitness.{u} := h
      exact not_isArtinianRing_booleanWitness inferInstance)

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_5` -/

/-- **Semisimplicity is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000005`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is semisimple, but a
semisimple ring is Artinian (Wedderburn–Artin) and `BooleanWitness` is not
(`not_isArtinianRing_booleanWitness`).

Informally: `∏_ℕ 𝔽₂` is von Neumann regular of Krull dimension `0`, so it is "locally a field" in
the strongest possible sense, yet it is an infinite product rather than a finite one.
Semisimplicity is exactly the *finiteness* of that product, which the unbounded family of primes in
`MP_11` cannot see.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_5 : ¬ MP_11 P_5 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact (inferInstance : IsSemisimpleRing K)
  · intro h
    have hss : IsSemisimpleRing _ := h
    exact not_isArtinianRing_booleanWitness inferInstance

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

end DartLean
