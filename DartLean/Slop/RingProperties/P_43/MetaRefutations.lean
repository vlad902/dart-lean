module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingMetaProperty
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Hand-written refutations for `P_43` (finite rings)

DaRT records `has_metaproperty: false` with no witness for `MP_12` and `MP_14`.  One witness
serves both: `𝔽₂` (lifted to `Type u`) is finite, but `𝔽₂[X]` and `𝔽₂⟦X⟧` are infinite
(the powers `Xⁿ` are pairwise distinct over any nontrivial ring). -/

namespace DartLean

universe u

/-- `𝔽₂` lifted to `Type u` is finite. -/
theorem P_43_ulift_zmod2 : (P_43.{u} : RingProperty).left (ULift.{u} (ZMod 2)) :=
  P_43.ulift_iff.{0, u}.mpr (inferInstanceAs (Finite (ZMod 2)))

/-- Over a nontrivial ring, `n ↦ Xⁿ ∈ R⟦X⟧` is injective, so `R⟦X⟧` is infinite. -/
theorem powerSeries_infinite (R : Type*) [Ring R] [Nontrivial R] : Infinite (PowerSeries R) :=
  Infinite.of_injective (fun n : ℕ => (PowerSeries.X : PowerSeries R) ^ n) fun m n h => by
    have := congrArg (PowerSeries.coeff n) h
    by_contra hmn
    simp [PowerSeries.coeff_X_pow] at this
    exact hmn this.symm

@[dart_metaproperty]
theorem not_MP_14_P_43.{u'} : ¬ MP_14.{u'} P_43 := by
  intro h
  dsimp [MP_14] at h
  have : Finite (PowerSeries (ULift.{u'} (ZMod 2))) := h P_43_ulift_zmod2
  have := powerSeries_infinite (ULift.{u'} (ZMod 2))
  exact not_finite (PowerSeries (ULift.{u'} (ZMod 2)))

/-- DaRT: `PROP_000043` (finite) is not stable under arbitrary products (`METAPROP_000006`),
witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: `𝔽₂` is finite (`P_43_ulift_zmod2`), but `BooleanWitness`
is not even countable (`not_countable_booleanWitness`, `DartLean/Slop/Framework/LocalMetaProperty.lean`;
`Finite → Countable` closes the gap). -/
@[dart_metaproperty]
theorem not_MP_6_P_43 : ¬ MP_6.{u} P_43 :=
  not_MP_6_of_booleanWitness (P := P_43) P_43_ulift_zmod2
    (fun h => not_countable_booleanWitness (@Finite.to_countable _ h))

/-! ### `MP_11` (locality) is **FALSE** for `P_43` -/

/-- **Finiteness is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000043`).

The *finite-stalk* refinement of the Boolean-ring engine: a Boolean local ring is literally
`𝔽₂` (`finite_localizationAtPrime_of_boolean`), so every stalk of `BooleanWitness` is a **finite**
field — the plain "holds for all fields" hypothesis would be false here, since `ℚ` is an infinite
field.  But `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` is infinite (`not_finite_booleanWitness`).

This is the cleanest possible failure of locality: cardinality is invisible to the stalks, since
every stalk of `∏_{n ∈ ℕ} 𝔽₂` has exactly two elements.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_43 : ¬ MP_11 P_43 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_ not_finite_booleanWitness
  intro K _ _ hfin
  exact hfin

/-- `PROP_000043` (finite) does not satisfy `METAPROP_000015` (finite-type commutative
algebras) — Rule I: `𝔽₂` is a finite field but `𝔽₂[X]` (a finite-type `𝔽₂`-algebra) is
infinite, the same witness as `not_MP_12_P_43`. -/
@[dart_metaproperty]
theorem not_MP_15_P_43.{u'} : ¬ MP_15.{u'} P_43 := by
  refine not_MP_15_of_polynomial (R := ULift.{u'} (ZMod 2)) P_43_ulift_zmod2 ?_
  intro h
  have : Finite (Polynomial (ULift.{u'} (ZMod 2))) := h
  exact not_finite (Polynomial (ULift.{u'} (ZMod 2)))

end DartLean
