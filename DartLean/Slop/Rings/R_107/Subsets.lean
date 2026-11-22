module

public import DartLean.Slop.Rings.R_107.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Cardinal Filter

namespace DartLean

@[dart_ring_fact]
theorem R_107_jacobson_eq (prm : R_107.Param) : Ring.jacobson (R_107 prm) = ⊥ := by
  have := Ideal.bot_isMaximal (K := R_107 prm)
  exact le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_107_units_eq (prm : R_107.Param) : units (R_107 prm) = {x : R_107 prm | x ≠ 0} := by
  dsimp [units]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_107_idempotents_eq (prm : R_107.Param) : idempotents (R_107 prm) = {0, 1} := by
  dsimp [idempotents]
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
theorem R_107_nilpotents_eq (prm : R_107.Param) : nilpotents (R_107 prm) = {0} := by
  dsimp [nilpotents]
  simp

@[dart_ring_fact]
theorem R_107_zeroDivisors_eq (prm : R_107.Param) : zeroDivisors (R_107 prm) = {0} := by
  dsimp [zeroDivisors]
  simp

/-- **`SUBSET_000010` for `RING_000107`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_107_maximalIdeal_eq (prm : R_107.Param) : IsLocalRing.maximalIdeal (R_107 prm) = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
