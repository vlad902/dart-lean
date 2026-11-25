module

public import DartLean.Slop.FPF.FPFQuasiContinuous

@[expose] public section

universe u

namespace DartLean

/-! # Semicommutative left FPF rings are left quasi-continuous

For disjoint left ideals, the product of their cyclic quotients is faithful. Left FPF forces
the two right annihilators to generate the unit two-sided ideal. Semicommutativity
makes the right annihilator of every left ideal two-sided.
The right annihilators therefore add up to the whole ring, which gives left
quasi-continuity by the annihilator-sum criterion.

The disjoint annihilator computation for two-sided ideals is in
Faith–Page (Prop. 3.1A.2) and the criterion in Nicholson–Yousif (Thm. 6.31). No published
source is known for the deduction under the stated hypotheses.
-/

variable {R : Type u} [Ring R]

/-- A semicommutative left FPF ring is left quasi-continuous. -/
@[dart_ring_theorem]
theorem T_101305 :
    P_79.{u}.left R ∧ P_32 R → P_109.left R :=
  fun ⟨h79, h32⟩ => p109_of_annSplit (FPFQuasiContinuous.annSplit_of_semicommutative h79 h32)

/-- The mirrored right FPF statement. -/
theorem T_101305_mirror :
    P_79.{u}.right R ∧ P_32 R → P_109.right R :=
  fun ⟨h79, h32⟩ => T_101305 (R := Rᵐᵒᵖ) ⟨h79, P_32.symmetric h32⟩

end DartLean
