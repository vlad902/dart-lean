module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.GroupWithZero.Opposite

@[expose] public section

/-! # Regular elements and the opposite monoid

`x` is regular (a non-zero-divisor on both sides) in `R` iff `op x` is regular in `Rᵐᵒᵖ`. -/

namespace DartLean

open MulOpposite

variable {R : Type*} [MonoidWithZero R]

theorem op_mem_nonZeroDivisors_iff {x : R} :
    op x ∈ nonZeroDivisors Rᵐᵒᵖ ↔ x ∈ nonZeroDivisors R := by
  simp only [mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · exact op_injective (hR (op y) (by simpa using congrArg op hy))
    · exact op_injective (hL (op y) (by simpa using congrArg op hy))
  · rintro ⟨hL, hR⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · exact unop_injective (hR y.unop (by simpa using congrArg unop hy))
    · exact unop_injective (hL y.unop (by simpa using congrArg unop hy))

theorem unop_mem_nonZeroDivisors_iff {x : Rᵐᵒᵖ} :
    x.unop ∈ nonZeroDivisors R ↔ x ∈ nonZeroDivisors Rᵐᵒᵖ := by
  rw [← op_mem_nonZeroDivisors_iff, op_unop]

theorem op_mem_nonZeroDivisors {x : R} (hx : x ∈ nonZeroDivisors R) :
    op x ∈ nonZeroDivisors Rᵐᵒᵖ :=
  op_mem_nonZeroDivisors_iff.2 hx

theorem unop_mem_nonZeroDivisors {x : Rᵐᵒᵖ} (hx : x ∈ nonZeroDivisors Rᵐᵒᵖ) :
    x.unop ∈ nonZeroDivisors R :=
  unop_mem_nonZeroDivisors_iff.2 hx

end DartLean
