module

public import DartLean.Slop.Rings.R_106.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_106_jacobson_eq : Ring.jacobson R_106 = ⊥ := by
  dsimp [R_106]
  have := Ideal.bot_isMaximal (K := R_106)
  exact le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_106_units_eq : units R_106 = {x : R_106 | x ≠ 0} := by
  dsimp [units, R_106]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_106_idempotents_eq : idempotents R_106 = {0, 1} := by
  dsimp [R_106, idempotents]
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
theorem R_106_nilpotents_eq : nilpotents R_106 = {0} := by
  dsimp [R_106, nilpotents]
  simp

@[dart_ring_fact]
theorem R_106_zeroDivisors_eq : zeroDivisors R_106 = {0} := by
  dsimp [R_106, zeroDivisors]
  simp

/-- **`SUBSET_000010` for `RING_000106`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_106_maximalIdeal_eq : IsLocalRing.maximalIdeal R_106 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
