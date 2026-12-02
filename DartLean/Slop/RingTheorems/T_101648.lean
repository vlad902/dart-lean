module

public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.ChainConditions.BezoutNilSupports
public import DartLean.Slop.Radicals.PrimeRadicalNilpotentPI

@[expose] public section

/-! # Right annihilator ACC in PI left Bézout rings

Herstein–Small, *Nil rings satisfying certain chain conditions: an addendum*,
Canad. J. Math. 18 (1966), 300–302, Theorem 1, makes the prime radical
nilpotent in the relative formulation. The
quotient is left Goldie by the PI support argument. The nil-kernel reduction
then transfers the right annihilator chain condition.
The literature check found no published source for this full implication.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101648 :
    P_51 R ∧ P_67.left R ∧ P_88.right R ∧ P_89.left R → P_89.right R := by
  rintro ⟨hpi, hb, hacc, hAnn⟩
  let N := (primeRadical R).asIdeal
  let f : R →+* R ⧸ N := Ideal.Quotient.mk N
  have hnil : IsNilpotent N := HSNilPI.isNilpotent_primeRadical_of_left hpi hAnn
  have h11 : P_11 (R ⧸ N) := MarkovMaxPICore.P_11_quotient_primeRadical
  have h86 := BezoutNilSupports.goldie_left_quotient_of_pi f Ideal.Quotient.mk_surjective
    N (fun _ => Ideal.Quotient.eq_zero_iff_mem) hnil hb hacc h11 hpi
  exact BezoutGoldieNilKernel.P_89_right_of_quotient f Ideal.Quotient.mk_surjective
    (by simpa only [f, Ideal.mk_ker] using hnil) hb hacc h11 h86

theorem T_101648_mirror :
    P_51 R ∧ P_67.right R ∧ P_88.left R ∧ P_89.right R → P_89.left R := by
  rintro ⟨hpi, hb, hacc, hAnn⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101648 (R := Rᵐᵒᵖ) ⟨P_51.symmetric hpi, hb, RingProperty.right_op_of_left R hacc, hAnn⟩)

end DartLean
