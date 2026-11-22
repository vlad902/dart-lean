module

public import DartLean.Slop.Rings.R_17.Def
public import DartLean.Slop.Rings.R_17.Properties
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_17_krullDim_eq : ringClassicalKrullDim R_17 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field _)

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

/-- DART's `DIM_000002` (composition length) for `RING_000017`: `1`, because `R_17` is a
division ring (`PROP_000002`). -/
@[dart_ring_fact]
theorem R_17_length_eq : Module.length R_17 R_17 = 1 :=
  length_self_eq_one_of_divisionRing R_17

/-- DART's `DIM_000002` (composition length) for `RING_000017`, **right** value: `1`.
`R_17` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_17_length_op_eq : Module.length R_17ᵐᵒᵖ R_17ᵐᵒᵖ = 1 := by
  rw [length_op_eq_length R_17]; exact R_17_length_eq

/-- DART's `DIM_000006` (uniform dimension) for `RING_000017`: **`1`, on the left**.
The field of constructible numbers is a division ring, so it is simple as a module over itself. -/
@[dart_ring_fact]
theorem R_17_udim_eq : udim R_17 R_17 = 1 := udim_self_eq_one R_17

/-- DART's `DIM_000006` for `RING_000017` **on the right**: also `1` — `R_17ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_fact]
theorem R_17_udim_op_eq : udim R_17ᵐᵒᵖ R_17ᵐᵒᵖ = 1 := udim_self_eq_one R_17ᵐᵒᵖ

end DartLean
