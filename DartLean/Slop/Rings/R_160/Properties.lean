module

public import DartLean.Slop.Excellence.DedekindExcellent
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.Slop.Rings.R_160.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.RingProperties.P_160.Def

@[expose] public section

/-! # `R_160`: ring-property facts

Proofs of `P_m` facts about `R_160` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000160` is a discrete valuation ring** (DART's `PROP_000160`, recorded **has**), with
uniformizer `2`.  This is `AlgebraicPadicInt.instIsDiscreteValuationRing` at `p = 2`: every nonzero
`x ∈ ℤ₂` is `u · 2ⁿ` with `u ∈ ℤ₂ˣ`, and if `x` is algebraic then so are `u = x / 2ⁿ` and `u⁻¹`,
so `u` is already a unit of `R_160`. -/
noncomputable instance R_160_isDiscreteValuationRing : IsDiscreteValuationRing R_160 :=
  inferInstanceAs (IsDiscreteValuationRing ↥(AlgebraicPadicInt.algSubring 2))

instance R_160_isLocalRing : IsLocalRing R_160 := inferInstance

@[dart_ring_property]
theorem P_160_R_160 : P_160 R_160 :=
  ⟨CommMagma.to_isCommutative, inferInstance, R_160_isDiscreteValuationRing⟩

end

section

/-- `R_160` has characteristic zero: it is a subring of `ℤ₂`. -/
instance R_160_charZero : CharZero R_160 := by unfold R_160; infer_instance

/-- **The Henselization of `ℤ_(2)` is excellent (`PROP_000136`).**  `R_160` is a discrete valuation
ring (`R_160_isDiscreteValuationRing`), hence a Dedekind domain, hence regular of Krull dimension
`≤ 1`; and it has characteristic zero.  Such a ring is a G-ring and J-2 (Stacks 07QS,
`DartLean/Slop/Excellence/DedekindExcellent.lean`) and, being regular, universally catenary. -/
@[dart_ring_property]
theorem P_136_R_160 : P_136 R_160 := by
  dsimp [P_136]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_of_charZero_dimensionLEOne R_160,
    isJ2_of_charZero_dimensionLEOne R_160⟩, isUniversallyCatenaryRing_of_isRegularRing R_160⟩

end

section

/-- `R_160 = ℤ₂ ∩ ℚ̄` is **countable**, matching DART's `PROP_000149` row for `RING_000160` (its
reason: "subset of algebraic elements over `ℤ_(p)`").  With the repaired encoding this is exactly
"an algebraic extension of a countable domain is countable" (`countable_of_isAlgebraic`) applied
to `ℤ`: every element of `R_160` is, by definition, algebraic over `ℤ`. -/
instance R_160_countable : Countable R_160 :=
  countable_of_isAlgebraic ℤ ↥(AlgebraicPadicInt.algSubring 2)

@[dart_ring_property]
theorem P_149_R_160 : P_149 R_160 := R_160_countable

end

section

/-- **`RING_000160` is Henselian local** (DART's `PROP_000150`, recorded **has**; DART's reason is
just "It's a Henselization!").  Mathlib has the *property* `HenselianLocalRing` but no
Henselization *construction*, so this is proved directly, as
`AlgebraicPadicInt.instHenselianLocalRing` at `p = 2`: a monic `f` over `ℤ₂ ∩ ℚ̄` with a simple root
mod the maximal ideal gets a root `z ∈ ℤ₂` from Hensel's lemma in the complete ring `ℤ₂`, and `z`
is algebraic over `ℤ` because it is integral over `ℤ₂ ∩ ℚ̄`, which is algebraic over `ℤ` — so `z`
lands back in the ring. -/
noncomputable instance R_160_henselianLocalRing : HenselianLocalRing R_160 :=
  inferInstanceAs (HenselianLocalRing ↥(AlgebraicPadicInt.algSubring 2))

@[dart_ring_property]
theorem P_150_R_160 : P_150 R_160 := ⟨CommMagma.to_isCommutative, R_160_henselianLocalRing⟩

end

end DartLean
