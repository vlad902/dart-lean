module

public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Ring
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Tactic.LinearCombination
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_85_jacobson_eq : Ring.jacobson R_85 = ⊥ := by
  dsimp [R_85]
  have := Ideal.bot_isMaximal (K := R_85)
  exact le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_85_units_eq : units R_85 = {x : R_85 | x ≠ 0} := by
  dsimp [units, R_85]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_85_idempotents_eq : idempotents R_85 = {0, 1} := by
  dsimp [R_85, idempotents]
  ext x
  simp only [IsIdempotentElem, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

@[dart_ring_fact]
theorem R_85_nilpotents_eq : nilpotents R_85 = {0} := by
  dsimp [R_85, nilpotents]
  simp

@[dart_ring_fact]
theorem R_85_zeroDivisors_eq : zeroDivisors R_85 = {0} := by
  dsimp [R_85, zeroDivisors]
  simp

/-- **`SUBSET_000010` for `RING_000085`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_85_maximalIdeal_eq : IsLocalRing.maximalIdeal R_85 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
