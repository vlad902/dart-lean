module

public import DartLean.Slop.Rings.R_166.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_166_jacobson_eq : Ring.jacobson R_166 = ⊥ := R_166.jacobson_eq_bot

@[dart_ring_fact]
theorem R_166_zeroDivisors_eq : zeroDivisors R_166 = {0} := by
  dsimp [R_166, zeroDivisors]
  ext x
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := FreeAlgebra ℤ ℕ))).trans not_not

@[dart_ring_fact]
theorem R_166_idempotents_eq : idempotents R_166 = {0, 1} := by
  dsimp [R_166, idempotents]
  ext x
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := FreeAlgebra ℤ ℕ)

@[dart_ring_fact]
theorem R_166_nilpotents_eq : nilpotents R_166 = {0} := by
  dsimp [R_166, nilpotents]
  ext x
  exact isNilpotent_iff_eq_zero

/-- The units of `ℤ⟨x_0, x_1, …⟩` are `±1`. -/
@[dart_ring_fact]
theorem R_166_units_eq : units R_166 = {1, -1} := by
  ext x
  refine (FreeAlgebra.isUnit_iff_of_noZeroDivisors (R := ℤ) (X := ℕ)
    (x := (x : FreeAlgebra ℤ ℕ))).trans ?_
  simp only [Int.isUnit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl | rfl, rfl⟩
    · exact Or.inl (map_one _)
    · exact Or.inr (by rw [map_neg, map_one]; rfl)
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, by rw [map_one]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one]; exact h⟩

end DartLean
