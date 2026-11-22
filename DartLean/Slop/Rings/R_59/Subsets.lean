module

public import DartLean.Slop.Rings.R_59.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

/-- DART's `SUBSET_000009`: the zero divisors are `{0}`. -/
@[dart_ring_fact]
theorem R_59_zeroDivisors_eq : zeroDivisors R_59 = {0} := by
  dsimp [zeroDivisors]
  ext r
  simp [mem_nonZeroDivisors_iff_ne_zero]

/-- DART's `SUBSET_000003`: the nilpotents are `{0}`. -/
@[dart_ring_fact]
theorem R_59_nilpotents_eq : nilpotents R_59 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

/-- DART's `SUBSET_000004`: the idempotents are `{0, 1}`. -/
@[dart_ring_fact]
theorem R_59_idempotents_eq : idempotents R_59 = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp [IsIdempotentElem.iff_eq_zero_or_one]

/-- The units of Malcev's domain `ℚ[M]` are the nonzero scalars: `M` has unique products and is
graded by normal-form length, with only `1` of length `0`. -/
theorem R_59_mem_units_iff (x : R_59) :
    x ∈ units R_59 ↔ ∃ c : ℚ, c ≠ 0 ∧ x = MonoidAlgebra.single (1 : M_59) c := by
  refine (MonoidAlgebra.isUnit_iff_of_uniqueProds_of_grading (D := ℚ) (G := M_59)
    (fun m => (nf59 m).length) (fun a b => by rw [nf59_mul, R_59.length_mulN])
    (fun a ha => nf59_injective (by rw [nf59_one]; exact List.eq_nil_of_length_eq_zero ha))
    (p := (x : MonoidAlgebra ℚ M_59))).trans ?_
  simp only [isUnit_iff_ne_zero]

/-- `units R_59` as a set (`R_59_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_59_units_eq :
    (units R_59 : Set R_59) = {x : R_59 | ∃ c : ℚ, c ≠ 0 ∧ x = MonoidAlgebra.single (1 : M_59) c} :=
  Set.ext fun y => R_59_mem_units_iff (x := y)

end DartLean
