module

public import DartLean.Slop.FPF.AbelianTopFPFOppositeOre

@[expose] public section

namespace DartLean

/-! # Top regular left FPF quasi-duo rings are Ore on both sides

Quasi-duo makes the semiprimitive quotient abelian. Von Neumann regularity of the abelian semiprimitive quotient makes it exchange.
The common argument uses a faithful graph quotient, stable range one, and essentiality of
principal left ideals to produce a regular right denominator. The same-handed Ore result
gives the other side. The proof is original to this project. The FPF and quasi-duo literature
search found related results on semiprime FPF rings and on the semiprimitive quotient.
-/

universe u

variable {R : Type u} [Ring R]

/-- A top regular left FPF left quasi-duo ring is left and right Ore. -/
@[dart_ring_theorem]
theorem T_101302 :
    P_79.{u}.left R ∧ P_96.left R ∧ P_31 R → P_94.left R ∧ P_94.right R := by
  rintro ⟨h79, h96, h31⟩
  have hab := isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo h96)
  exact AbelianTopFPF.P_94_both_of_left_FPF
    (isExchange_of_vonNeumannRegular_of_isAbelianRing h31 hab) hab h79

/-- The mirrored right FPF statement. -/
theorem T_101302_mirror :
    P_79.{u}.right R ∧ P_96.right R ∧ P_31 R → P_94.right R ∧ P_94.left R := by
  rintro ⟨h79, h96, h31⟩
  obtain ⟨hl, hr⟩ := T_101302 (R := Rᵐᵒᵖ) ⟨h79, h96, P_31.symmetric h31⟩
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

end DartLean
