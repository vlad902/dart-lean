module

public import DartLean.Slop.Rings.R_166.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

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
