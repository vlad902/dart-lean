module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.Slop.Rings.R_193.DimensionAux
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! # Krull dimension of `Int(ℤ)`

`R_193_ringKrullDim_eq : ringKrullDim Int(ℤ) = 2`, Cahen–Chabert §V.1 fiber argument.
-/

@[expose] public section

open Polynomial

namespace DartLean

/-- **DART `RING_000193`, `DIM_000001`**: `Int(ℤ)` has Krull dimension `2`
(Cahen–Chabert, *Integer-Valued Polynomials*, Remark VI.1.8(i)). -/
@[dart_ring_fact]
theorem R_193_krullDim_eq : ringClassicalKrullDim R_193 = 2 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (le_antisymm R_193.R_193_ringKrullDim_le R_193.R_193_two_le_ringKrullDim)

/-- **`#R_193 = ℵ₀`** (DART `DIM_000003`): a subring of the countable `ℚ[X]`, infinite since it surjects onto `ℤ` by evaluation. -/
@[dart_ring_fact]
theorem R_193_card_eq : Cardinal.mk R_193 = Cardinal.aleph0 := by
  have : Countable R_193 := inferInstanceAs (Countable (R_193 : Subring (Polynomial ℚ)))
  have : Infinite R_193 := Infinite.of_surjective (evalInt 0) (evalInt_surjective 0)
  exact Cardinal.mk_eq_aleph0 R_193

end DartLean
