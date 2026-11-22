module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.RingProperties.P_113.Motzkin
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_113` (Euclidean domain)

DART records `MP_9` (localization) for `PROP_000113`, the only positive metaproperty record for
this property.

**The mathematics.** A localization `S⁻¹R` of a Euclidean domain `R`, at any multiplicative set
`S` avoiding `0` (forced here by the hypothesis `Nontrivial (Localization S)`), is again a
Euclidean domain. This is a genuine classical theorem, not a triviality: T. Motzkin, "The Euclidean
algorithm", *Bull. Amer. Math. Soc.* 55 (1949), §4, and P. Samuel, "About Euclidean rings",
*J. Algebra* 19 (1971), Prop. 7, both prove it (see also P. L. Clark, "A Note on Euclidean Order
Types", arXiv:1208.0977, Thm. 18, for a modern writeup — the *Euclidean order type* `e(S⁻¹R)` of
the localization is `≤ e(R)`). It is developed in
`DartLean.Slop.RingProperties.P_113.Motzkin`: Motzkin's transfinite filtration `stage A α` and its
ordinal-valued `rank`, the two directions of Motzkin's characterisation, and the transport of the
filtration along a localization. Since an `ℕ`-valued `δ` puts every element in a finite layer, the
localization again has finite ranks, i.e. an `ℕ`-valued Euclidean function
(`Motzkin.exists_nat_isEuclideanDomain_localization`). -/

@[dart_metaproperty]
theorem MP_9_P_113 : MP_9 P_113 := by
  dsimp [MP_9, P_113, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hED, δ, hδ⟩ := h
  exact ⟨inferInstance,
    Motzkin.exists_nat_isEuclideanDomain_localization S (Localization S) hED δ hδ⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000113`).

`PROP_000113` ("Euclidean domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_113.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_113 : MP_10 P_113 := MP_10_of_isMulCommutative P_113 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000113`).

`PROP_000113` ("Euclidean domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_113.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_113 : MP_8 P_113 := MP_8_of_isMulCommutative P_113 fun ⟨h, _⟩ ↦ h

theorem P_113_qWitness : P_113 QWitness.{u} := P_113.of_field _

end DartLean
