module

public import DartLean.Slop.FPF.FPFRickartQuotient
public import DartLean.Slop.RingTheorems.T_101223
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.Localization.OreStructureTheorems

@[expose] public section

/-! # Left Rickart, right FPF rings are left Ore

For `a` and a regular `c`, the map `c r ↦ a r` extends to the injective hull of the regular module.
Clearing the value at `1` gives `x a = y c`, and the left Rickart condition makes `x` regular.

For finite right uniform dimension the Ore condition is due to Faticoni, *Localization in finite
dimensional FPF rings*, Pacific J. Math. 134 (1988), Corollary 3.3(c), p. 90. No published
source is known without that hypothesis.
-/

namespace DartLean

open FPFRickartQuotient

universe u

variable {R : Type u} [Ring R]

/-- Right Rickart left FPF rings are right Ore. -/
theorem T_102609_mirror : P_72.right R ∧ P_79.left R → P_94.right R := by
  rintro ⟨h72, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  refine PIROre.P_94_left_of_forall_exists (A := Rᵐᵒᵖ) fun a c hc => ?_
  obtain ⟨x, hx, y, h⟩ := exists_right_ore hι (isRightRickartRing_of_P_72_right h72) h79 a.unop
    (unop_mem_nonZeroDivisors hc)
  exact ⟨.op x, op_mem_nonZeroDivisors hx, .op y, MulOpposite.unop_injective h⟩

/-- Left Rickart right FPF rings are left Ore. -/
@[dart_ring_theorem]
theorem T_102609 : P_72.left R ∧ P_79.right R → P_94.left R := fun ⟨h72, h79⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_102609_mirror (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h72, h79⟩)

end DartLean
