module

public import DartLean.Slop.FPF.AbelianTopFPFOppositeOre

@[expose] public section

namespace DartLean

/-! # Exchange left FPF quasi-duo rings are Ore on both sides

Quasi-duo makes the semiprimitive quotient abelian. Exchange passes to the semiprimitive quotient.
The common argument uses a faithful graph quotient, stable range one, and essentiality of
principal left ideals to produce a regular right denominator. The same-handed Ore result
gives the other side. The proof is original to this project. The FPF and quasi-duo literature
search found related results on semiprime FPF rings and on the semiprimitive quotient.
-/

universe u

variable {R : Type u} [Ring R]

/-- An exchange left FPF left quasi-duo ring is left and right Ore. -/
@[dart_ring_theorem]
theorem T_101301 :
    P_79.{u}.left R ∧ P_96.left R ∧ P_47 R → P_94.left R ∧ P_94.right R := by
  rintro ⟨h79, h96, h47⟩
  have hab := isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo h96)
  exact AbelianTopFPF.P_94_both_of_left_FPF
    (IsExchange.surjective h47 _ Ideal.Quotient.mk_surjective) hab h79

/-- The mirrored right FPF statement. -/
theorem T_101301_mirror :
    P_79.{u}.right R ∧ P_96.right R ∧ P_47 R → P_94.right R ∧ P_94.left R := by
  rintro ⟨h79, h96, h47⟩
  obtain ⟨hl, hr⟩ := T_101301 (R := Rᵐᵒᵖ) ⟨h79, h96, P_47.symmetric h47⟩
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

end DartLean
