module

public import DartLean.Slop.Radicals.JacobsonIdempotent
public import TauCeti.RingTheory.Idempotents.Lifting.Jacobson

@[expose] public section

namespace DartLean

universe u

/-! # Idempotents congruent modulo the Jacobson radical are conjugate

If `x` and `e` are idempotents with `x - e ∈ J(R)`, they have the same image in `R ⧸ J(R)`,
so TauCeti's `IsIdempotentElem.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson` conjugates
them by a unit congruent to `1` modulo `J(R)`. -/

/-- **Idempotents congruent modulo `J(R)` are conjugate.** -/
theorem exists_unit_conj_of_sub_mem_jacobson {R : Type u} [Ring R] {x e : R}
    (hx : IsIdempotentElem x) (he : IsIdempotentElem e) (h : x - e ∈ Ring.jacobson R) :
    ∃ y : Rˣ, x = ↑y * e * ↑y⁻¹ := by
  have hq : Ideal.Quotient.mk (Ring.jacobson R) x =
      Ideal.Quotient.mk (Ring.jacobson R) e :=
    (Ideal.Quotient.eq (I := Ring.jacobson R)).mpr h
  obtain ⟨u, -, -, hu⟩ :=
    hx.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson
      (f := Ideal.Quotient.mk (Ring.jacobson R)) (le_of_eq (Ideal.mk_ker (I := Ring.jacobson R))) he hq
  refine ⟨u, ?_⟩
  rw [← hu]
  simp [mul_assoc]

end DartLean
