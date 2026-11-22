module

public import DartLean.Slop.Rings.R_18.Def
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Rat.Encodable
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_18_card_eq : Cardinal.mk R_18 = ℵ₀ := by
  dsimp [R_18]
  have h : ∀ x : AlgebraicClosure ℚ, IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic
  rw [← Cardinal.mk_congr (Equiv.subtypeUnivEquiv h)]
  exact Algebraic.cardinalMk_of_countable_of_charZero ℚ (AlgebraicClosure ℚ)

end DartLean
