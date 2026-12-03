module

public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

namespace DartLean

universe u

/-! # Idempotents congruent modulo the Jacobson radical are conjugate

If `x` and `e` are idempotents with `x - e ∈ J(R)`, then `v = x e + (1 - x)(1 - e) = 1 + (x - e)(2e - 1)`
is a unit with `x v = v e`, so `x = v e v⁻¹`. -/

/-- **Idempotents congruent modulo `J(R)` are conjugate.** -/
theorem exists_unit_conj_of_sub_mem_jacobson {R : Type u} [Ring R] {x e : R}
    (hx : IsIdempotentElem x) (he : IsIdempotentElem e) (h : x - e ∈ Ring.jacobson R) :
    ∃ y : Rˣ, x = ↑y * e * ↑y⁻¹ := by
  have hv : x * e + (1 - x) * (1 - e) = 1 + 1 * ((x - e) * (2 * e - 1)) * 1 := by
    have h2 : (x - e) * (2 * e - 1) = 2 * (x * e) - x - 2 * (e * e) + e := by noncomm_ring
    rw [h2, he.eq]
    noncomm_ring
  have hu : IsUnit (x * e + (1 - x) * (1 - e)) := by
    rw [hv]
    exact mem_jacobson_iff_isUnit.mp ((Ring.jacobson R).mul_mem_right _ h) 1 1
  obtain ⟨y, hy⟩ := hu
  refine ⟨y, ?_⟩
  have hxv : x * ↑y = ↑y * e := by
    rw [hy]
    have h1 : x * (x * e + (1 - x) * (1 - e)) = x * x * e + (x - x * x) * (1 - e) := by
      noncomm_ring
    have h2 : (x * e + (1 - x) * (1 - e)) * e = x * (e * e) + (1 - x) * (e - e * e) := by
      noncomm_ring
    rw [h1, h2, hx.eq, he.eq, sub_self, sub_self, zero_mul, mul_zero]
  calc x = x * ↑y * ↑y⁻¹ := by simp
    _ = ↑y * e * ↑y⁻¹ := by rw [hxv]

end DartLean
