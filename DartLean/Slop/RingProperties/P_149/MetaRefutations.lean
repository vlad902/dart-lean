module

public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000149` (countable) is not stable under arbitrary products
(`METAPROP_000006`), witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: `𝔽₂` is countable (finite, even), but
`BooleanWitness` has cardinality `2^ℵ₀` (`not_countable_booleanWitness`,
`DartLean/Slop/Framework/LocalMetaProperty.lean`). Same mechanism as the polynomial/power-series
refutations in `P_149/Meta.lean`. -/
@[dart_metaproperty]
theorem not_MP_6_P_149.{u} : ¬ MP_6.{u} P_149 :=
  not_MP_6_of_booleanWitness (P := P_149) (inferInstance : Countable F2Witness.{u})
    not_countable_booleanWitness

/-! ### `MP_11` (locality) is **FALSE** for `P_149` -/

/-- **Countability is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000149`).

As for `PROP_000043`, via the finite-stalk engine: every stalk of `BooleanWitness` is `𝔽₂`
(`finite_localizationAtPrime_of_boolean`), hence countable, while
`BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` has cardinality `2^ℵ₀` (`not_countable_booleanWitness`, via
Cantor's theorem `#(Set ℕ) = 2^ℵ₀ > ℵ₀`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_149 : ¬ MP_11 P_149 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_
    not_countable_booleanWitness
  intro K _ _ hfin
  exact Finite.to_countable

section

open PowerSeries

/-- **`R⟦X⟧` is uncountable for every nontrivial `R`**: `f ↦ {n | coeff n f = 1}` maps `R⟦X⟧` onto
`Set ℕ`, whose cardinality is `2 ^ ℵ₀ > ℵ₀` by Cantor's theorem.  (Same argument as
`not_countable_booleanWitness` above, with the coefficient sequence in place of the product.) -/
theorem not_countable_powerSeries {R : Type u} [Semiring R] [Nontrivial R] :
    ¬ Countable R⟦X⟧ := by
  classical
  intro h
  have hs : Countable (Set ℕ) := by
    refine Function.Surjective.countable
      (f := fun f : R⟦X⟧ => {n | PowerSeries.coeff n f = 1}) ?_
    intro s
    refine ⟨PowerSeries.mk fun n => if n ∈ s then 1 else 0, ?_⟩
    ext n
    by_cases hn : n ∈ s <;> simp [hn]
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_set, Cardinal.mk_nat] at h1
  exact absurd h1 (not_le.mpr (Cardinal.cantor _))

end

end DartLean
