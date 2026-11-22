module

public import DartLean.Slop.Rings.R_17.Def
public import DartLean.Slop.Rings.R_17.Properties
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace DartLean

/-- DART records `R_17`'s cardinality as `ℵ₀`, i.e. `R_17` is countably infinite.

*Countable* (`≤ ℵ₀`) is `P_149_R_17`: the `sInf` definition gives `R_17_subfield ≤ K` for **every**
sqrt-closed subfield `K ⊆ ℝ`, and the real algebraic numbers `algClosureQR` are one such `K`
(`algClosureQR_mem_constructibleSubfields`) and are countable, being algebraic over the countable
field `ℚ`.  No generating/tower description of the `sInf` is needed — only its minimality.

*Infinite* (`≥ ℵ₀`) is characteristic zero: `R_17` is a subfield of `ℝ`. -/
@[dart_ring_fact]
theorem R_17_card_eq : Cardinal.mk R_17 = Cardinal.aleph0 := by
  have hcount : Countable R_17 := P_149_R_17
  have : CharZero R_17 := inferInstanceAs (CharZero R_17_subfield)
  have hinf : Infinite R_17 :=
    Infinite.of_injective (Nat.cast : ℕ → R_17) Nat.cast_injective
  exact le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hcount) (Cardinal.infinite_iff.mp hinf)

end DartLean
