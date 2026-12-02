module

public import DartLean.Slop.RingTheorems.T_101622
public import DartLean.Slop.Radicals.PrimeRadicalNilpotentPI
public import DartLean.Slop.Radicals.PrimeRadicalOp

@[expose] public section

/-! # Left Goldie from PI, Bézout, right ACCP and right annihilator ACC

Herstein–Small's theorem applied to the opposite ring gives nilpotence
of its prime radical, which is the opposite of the original prime radical.
The PI support proof and the nilpotent-kernel theorem then give left Goldie. Conversely, Lanski’s theorem gives nilpotence
of the prime radical in a left Goldie ring, so the same support argument gives
ACC on right annihilators.

No published source was found for this combination of hypotheses.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem isNilpotent_primeRadical_of_right (hpi : P_51 R) (hann : P_89.right R) :
    IsNilpotent (primeRadical R).asIdeal := by
  obtain ⟨n, hn⟩ := HSNilPI.isNilpotent_primeRadical_of_left (P_51.symmetric hpi) hann
  have heq : NCAdicCompletion.opIdeal (primeRadical R).asIdeal =
      (primeRadical Rᵐᵒᵖ).asIdeal := by
    ext x
    rw [NCAdicCompletion.mem_opIdeal, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_asIdeal,
      ← op_mem_primeRadical_op_iff, op_unop]
  refine ⟨n, le_bot_iff.mp fun x hx => ?_⟩
  have hm : op x ∈ NCAdicCompletion.opIdeal ((primeRadical R).asIdeal ^ n) :=
    NCAdicCompletion.mem_opIdeal.mpr hx
  rw [NCAdicCompletion.opIdeal_pow, heq, show (primeRadical Rᵐᵒᵖ).asIdeal ^ n = ⊥ from hn] at hm
  exact (Submodule.mem_bot R).mpr (op_injective ((Submodule.mem_bot Rᵐᵒᵖ).mp hm))

private theorem accRightAnnihilators_iff_leftGoldie (hpi : P_51 R) (hb : P_67.left R)
    (hacc : P_88.right R) : P_89.right R ↔ P_86.left R := by
  constructor
  · intro hann
    exact (BezoutNilSupports.chainConditions_of_pi_of_nilpotent_primeRadical
      (isNilpotent_primeRadical_of_right hpi hann) hpi hb hacc).1
  · intro h86
    have hnil := FisherNil.isNilpotent_of_goldie h86 (primeRadical R).asIdeal
      (fun _ hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
    exact (BezoutNilSupports.chainConditions_of_pi_of_nilpotent_primeRadical hnil hpi hb hacc).2

/-- In a PI, left Bézout ring with right ACCP, ACC on right annihilators is equivalent
to being left Goldie. -/
@[dart_ring_theorem]
theorem T_101625 : P_51 R ∧ P_67.left R ∧ P_88.right R ∧ P_89.right R ↔
    P_51 R ∧ P_67.left R ∧ P_88.right R ∧ P_86.left R := by
  constructor
  · rintro ⟨hp, hb, ha, hr⟩
    exact ⟨hp, hb, ha, (accRightAnnihilators_iff_leftGoldie hp hb ha).mp hr⟩
  · rintro ⟨hp, hb, ha, hg⟩
    exact ⟨hp, hb, ha, (accRightAnnihilators_iff_leftGoldie hp hb ha).mpr hg⟩

theorem T_101625_mirror : P_51 R ∧ P_67.right R ∧ P_88.left R ∧ P_89.left R ↔
    P_51 R ∧ P_67.right R ∧ P_88.left R ∧ P_86.right R := by
  constructor
  · rintro ⟨hp, hb, ha, hl⟩
    exact ⟨hp, hb, ha, (accRightAnnihilators_iff_leftGoldie (R := Rᵐᵒᵖ)
      (P_51.symmetric hp) hb (RingProperty.right_op_of_left R ha)).mp
      (RingProperty.right_op_of_left R hl)⟩
  · rintro ⟨hp, hb, ha, hg⟩
    exact ⟨hp, hb, ha, (RingProperty.left_iff_right_op R).mpr
      ((accRightAnnihilators_iff_leftGoldie (R := Rᵐᵒᵖ) (P_51.symmetric hp) hb
        (RingProperty.right_op_of_left R ha)).mpr hg)⟩

end DartLean
