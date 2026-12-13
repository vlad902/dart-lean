module

public import DartLean.Slop.RingTheorems.T_102125
public import DartLean.Slop.ChainConditions.BezoutGoldiePrimeRadicalQuotient
public import DartLean.Slop.RingTheorems.T_101875
public import DartLean.Slop.RingTheorems.T_101885

@[expose] public section

/-! # Crossed principal conditions imply right mininjectivity

The finite block decomposition of a left Goldie left Bézout ring with
right ACCP reduces to semiprime rings and left principal ideal rings.
Both are right mininjective by the Brauer lemma argument and the
principal-ideal case, respectively. No published source states the full
implication. The semiprime input is
Nicholson and Yousif, *Mininjective rings* (1997), p. 550.
-/

namespace DartLean

variable {R : Type u} [Ring R]

/-- The mininjectivity consequence of the finite crossed-condition decomposition. -/
theorem CrossedACCP.mininjective_of_leftGoldie (hb : IsBezout R) (hacc : P_88.right R)
    (hg : P_86.left R) : P_179.right R := by
  obtain ⟨n, A, _, e, hA⟩ := BezoutGoldieNilKernel.exists_ringEquiv_pi_of_leftGoldie hb hacc hg
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_179 (fun i => (A i)ᵐᵒᵖ)
      ((RingEquiv.op e).trans (RingEquiv.piMulOpposite A)) fun i => ?_
    obtain ⟨hbi, hacci, hcase⟩ := hA i
    rcases hcase with ⟨h11, _, _⟩ | h25
    · exact T_101875_right h11
    · exact T_101885 (BezoutACCP.isPrincipalIdealRing_of_semiperfect h25 hbi hacci)
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := e.injective.subsingleton
    exact T_101875_right (fun a _ => Subsingleton.elim a 0)

/-- Left Bézout with right ACC on principal ideals implies right mininjectivity. -/
@[dart_ring_theorem]
theorem T_102121 : P_67.left R ∧ P_88.right R → P_179.right R := by
  rintro ⟨hb, hacc⟩
  exact CrossedACCP.mininjective_of_leftGoldie hb hacc (T_102125 ⟨hacc, hb⟩)

theorem T_102121_mirror : P_67.right R ∧ P_88.left R → P_179.left R := by
  rintro ⟨hb, hacc⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_102121 (R := Rᵐᵒᵖ) ⟨hb, RingProperty.right_op_of_left R hacc⟩)

end DartLean
