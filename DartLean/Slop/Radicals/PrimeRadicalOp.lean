module

public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

namespace DartLean

/-! # The prime radical of `Rᵐᵒᵖ`

`TwoSidedIdeal.op` matches the two-sided ideals of `R` with those of `Rᵐᵒᵖ`, and primeness is
preserved: `a * r * b` in `Rᵐᵒᵖ` is `b * r * a` in `R`, and the condition `a ∈ P ∨ b ∈ P` is
symmetric in `a` and `b`. So the prime radical of `Rᵐᵒᵖ` is that of `R`, seen through `op`. -/

open MulOpposite

variable {R : Type*} [Ring R]

theorem op_mem_primeRadical_op_iff {x : R} : op x ∈ primeRadical Rᵐᵒᵖ ↔ x ∈ primeRadical R := by
  rw [mem_primeRadical, mem_primeRadical]
  refine ⟨fun h P hP => ?_, fun h P hP => ?_⟩
  · simpa using h P.op ((isPrimeIdeal_op _).mpr hP)
  · have hP' : P.unop.op = P := (TwoSidedIdeal.opOrderIso (R := R)).apply_symm_apply P
    simpa using h P.unop ((isPrimeIdeal_op _).mp (hP'.symm ▸ hP))

end DartLean
