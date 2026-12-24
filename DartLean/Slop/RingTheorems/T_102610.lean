module

public import DartLean.Slop.FPF.FPFRickartQuotient
public import DartLean.Slop.RingTheorems.T_101223
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # Left Rickart, right FPF, left co-Hopfian rings are right self-injective

An automorphism of the injective hull `E` of the regular module that sends `1` to `x` in `R` has
`l(x) = 0` by the left Rickart condition, so `x` is a unit. Clearing any point of `E` then puts it
in `R`. Hence `R = E`.

No published source is known.
-/

namespace DartLean

open FPFRickartQuotient

universe u

variable {R : Type u} [Ring R]

/-- Right Rickart left FPF right co-Hopfian rings are left self-injective. -/
theorem T_102610_mirror : P_72.right R ∧ P_79.left R ∧ P_83.right R → P_80.left R := by
  rintro ⟨h72, h79, h83⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact injective_of_isUnit hι (isRightRickartRing_of_P_72_right h72) h79 fun x hx =>
    (h83 (.op x) fun y hy =>
      MulOpposite.unop_injective (hx y.unop (congrArg MulOpposite.unop hy))).unop

/-- Left Rickart right FPF left co-Hopfian rings are right self-injective. -/
@[dart_ring_theorem]
theorem T_102610 : P_72.left R ∧ P_79.right R ∧ P_83.left R → P_80.right R :=
  fun ⟨h72, h79, h83⟩ => T_102610_mirror (R := Rᵐᵒᵖ)
    ⟨RingProperty.right_op_of_left R h72, h79, RingProperty.right_op_of_left R h83⟩

end DartLean
