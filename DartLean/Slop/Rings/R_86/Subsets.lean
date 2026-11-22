module

public import DartLean.Slop.Rings.R_86.Model
public import DartLean.Ring

@[expose] public section

open MvPolynomial Matrix

namespace DartLean

@[dart_ring_fact]
theorem R_86_nilpotents_eq : nilpotents R_86 = {0} := by
  have := R_86_isDomain; ext x; simp [nilpotents]

@[dart_ring_fact]
theorem R_86_idempotents_eq : idempotents R_86 = {0, 1} := by
  have := R_86_isDomain; ext x; simp [idempotents]

@[dart_ring_fact]
theorem R_86_zeroDivisors_eq : zeroDivisors R_86 = {0} := by
  have := R_86_isDomain; ext x; simp [zeroDivisors]

/-- **`SUB_2` for `RING_000086`**: the units are the nonzero rationals (the determinant-degree
`deg86` is additive on nonzero elements and vanishes only on `ℚ`). -/
theorem R_86_mem_units_iff (x : R_86) : x ∈ units R_86 ↔ ∃ c : ℚ, c ≠ 0 ∧ x = R_86.ratR c := by
  change IsUnit x ↔ _
  refine ⟨R_86.exists_ratR_of_isUnit, ?_⟩
  rintro ⟨c, hc, rfl⟩
  refine ⟨⟨R_86.ratR c, R_86.ratR c⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← R_86.ratR_mul, mul_inv_cancel₀ hc, R_86.ratR_one]
  · rw [← R_86.ratR_mul, inv_mul_cancel₀ hc, R_86.ratR_one]

/-- `units R_86` as a set (`R_86_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_86_units_eq :
    (units R_86 : Set R_86) = {x : R_86 | ∃ c : ℚ, c ≠ 0 ∧ x = R_86.ratR c} :=
  Set.ext fun y => R_86_mem_units_iff (x := y)

end DartLean
