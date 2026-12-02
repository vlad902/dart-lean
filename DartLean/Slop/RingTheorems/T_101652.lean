module

public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.RingTheorems.T_100270
public import DartLean.Slop.ChainConditions.BezoutNilSupports

@[expose] public section

/-! # Right annihilator ACC in NI left Goldie left Bézout rings

Lanski, *Nil subrings of Goldie rings are nilpotent*, Canad. J. Math. 21
(1969), 904–907, Theorem 1, makes the ideal of nilpotents nilpotent. Its quotient is
reduced, and the reduced support argument makes it left Goldie. The
nil-kernel reduction then gives right annihilator ACC.
The literature check found no published source for this full implication.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101652 :
    P_33 R ∧ P_67.left R ∧ P_86.left R ∧ P_88.right R → P_89.right R := by
  rintro ⟨hni, hb, hg, hacc⟩
  let N := NITwoPrimal.nilIdeal hni
  let f : R →+* R ⧸ N := Ideal.Quotient.mk N
  have hnil : IsNilpotent N := FisherNil.isNilpotent_of_goldie hg N (fun _ hx => hx)
  let : IsReduced (R ⧸ N) := ⟨fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, hk⟩ := hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change IsNilpotent a
    apply IsNilpotent.of_pow (m := k)
    refine (Ideal.Quotient.eq_zero_iff_mem (I := N)).mp ?_
    rw [map_pow, hk]⟩
  have h11 : P_11 (R ⧸ N) := fun a ha => by
    have hh := ha 1
    rw [mul_one] at hh
    exact IsNilpotent.eq_zero ⟨2, by rw [pow_two, hh]⟩
  have h86 := BezoutNilSupports.goldie_left_quotient_of_reduced f Ideal.Quotient.mk_surjective
    N (fun _ => Ideal.Quotient.eq_zero_iff_mem) hnil hb hacc
  exact BezoutGoldieNilKernel.P_89_right_of_quotient f Ideal.Quotient.mk_surjective
    (by simpa only [f, Ideal.mk_ker] using hnil) hb hacc h11 h86

theorem T_101652_mirror :
    P_33 R ∧ P_67.right R ∧ P_86.right R ∧ P_88.left R → P_89.left R := by
  rintro ⟨hni, hb, hg, hacc⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101652 (R := Rᵐᵒᵖ) ⟨P_33.symmetric hni, hb, hg, RingProperty.right_op_of_left R hacc⟩)

end DartLean
