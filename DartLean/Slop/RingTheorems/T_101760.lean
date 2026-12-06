module

public import DartLean.Slop.ChainConditions.BezoutGoldiePrimeRadicalQuotient
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.RingTheorems.T_60
public import DartLean.Slop.RingTheorems.T_100122

@[expose] public section

/-! # Left coherence and right annihilator ACC from left Goldie, left Bézout and right ACCP

The semisimple representation of a left Goldie ring shows that its prime
quotient is left Goldie when the ring is left Bézout. Lanski's nilpotence
theorem then permits the finite-block reduction. The semiprime factors are
left semihereditary and the semiperfect factors are left principal ideal
rings, so all factors are left coherent. Both kinds of factors also satisfy
ACC on right annihilators, giving a second conclusion.

No published source for this full implication is known. The block
reduction uses Robson, *Rings in which finitely generated right ideals are
principal*, Proc. London Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1
and 4.3, with sides interchanged. Nilpotence uses Lanski, *Nil subrings of
Goldie rings are nilpotent*, Canad. J. Math. 21 (1969), 904–907, Theorem 1.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101760 : P_86.left R ∧ P_67.left R ∧ P_88.right R →
    P_87.left R ∧ P_89.right R := by
  rintro ⟨hg, hb, hacc⟩
  obtain ⟨n, A, _, e, hA⟩ := BezoutGoldieNilKernel.exists_ringEquiv_pi_of_leftGoldie hb hacc hg
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    have hfac (i : Fin n) : P_87.left (A i) ∧ P_89.right (A i) := by
      obtain ⟨hb', hacc', hcases⟩ := hA i
      rcases hcases with ⟨h11, hg', hann⟩ | h25
      · exact ⟨T_60 (T_100122_left ⟨h11, hb', hg'⟩), hann⟩
      · have hpir := BezoutACCP.isPrincipalIdealRing_of_semiperfect h25 hb' hacc'
        exact ⟨T_11 (T_49.mp hpir).1, T_101608 ⟨hpir, T_100 h25.1⟩⟩
    exact ⟨PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_87 A e fun i => (hfac i).1,
      PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_89 (fun i => (A i)ᵐᵒᵖ)
        ((RingEquiv.op e).trans (RingEquiv.piMulOpposite A)) fun i => (hfac i).2⟩
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := e.injective.subsingleton
    exact ⟨T_11 (show IsNoetherianRing R from inferInstance),
      DistributiveNoetherianDuo.P_89_left_of_noetherian (R := Rᵐᵒᵖ) inferInstance⟩

theorem T_101760_mirror :
    P_86.right R ∧ P_67.right R ∧ P_88.left R → P_87.right R ∧ P_89.left R := by
  rintro ⟨hg, hb, hacc⟩
  obtain ⟨hcoh, hann⟩ := T_101760 (R := Rᵐᵒᵖ) ⟨hg, hb, RingProperty.right_op_of_left R hacc⟩
  exact ⟨hcoh, (RingProperty.left_iff_right_op R).mpr hann⟩

end DartLean
