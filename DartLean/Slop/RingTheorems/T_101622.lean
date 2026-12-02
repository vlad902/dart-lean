module

public import DartLean.Slop.ChainConditions.BezoutNilSupports
public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.RingProperties.P_67.Def

@[expose] public section

/-! # Left Goldie from PI, Bézout, right ACCP and nilpotent radical

The prime radical equals the nilpotent Jacobson radical. Rowen's center theorem
provides the supports in the semiprime quotient. A strict chain of annihilator
ideals there would give a strict chain of principal right ideals in the original
ring, through the nilpotent support lift and the Chinese remainder argument.
The nilpotent-kernel theorem transfers left Goldie to the original ring.

No published source was found for this combination of hypotheses.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- Passing through the prime radical suffices when it is nilpotent. -/
theorem BezoutNilSupports.chainConditions_of_pi_of_nilpotent_primeRadical
    (hnil : IsNilpotent (primeRadical R).asIdeal) (hpi : P_51 R) (hb : P_67.left R)
    (hacc : P_88.right R) : P_86.left R ∧ P_89.right R := by
  let N := (primeRadical R).asIdeal
  let f := Ideal.Quotient.mk N
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hN (a : R) : f a = 0 ↔ a ∈ N := Ideal.Quotient.eq_zero_iff_mem
  have hk : RingHom.ker f = N := by
    ext x
    exact RingHom.mem_ker.trans (hN x)
  have h11 : P_11 (R ⧸ N) := MarkovMaxPICore.P_11_quotient_primeRadical
  have h86 := BezoutNilSupports.goldie_left_quotient_of_pi f hf N hN hnil hb hacc h11 hpi
  exact BezoutGoldieNilKernel.chainConditions_of_quotient f hf (hk.symm ▸ hnil) hb hacc h11 h86

/-- Left Goldie under PI, left Bézout, right ACCP, and nilpotent
Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101622 : P_21 R ∧ P_51 R ∧ P_67.left R ∧ P_88.right R →
    P_86.left R := by
  rintro ⟨hJ, hpi, hb, hacc⟩
  have hN : (primeRadical R).asIdeal = Ring.jacobson R := by
    ext x
    rw [TwoSidedIdeal.mem_asIdeal]
    exact Set.ext_iff.mp (primeRadical_eq_jacobson_of_isNilpotent hJ) x
  exact (BezoutNilSupports.chainConditions_of_pi_of_nilpotent_primeRadical
    (hN.symm ▸ hJ) hpi hb hacc).1

theorem T_101622_mirror : P_21 R ∧ P_51 R ∧ P_67.right R ∧ P_88.left R →
    P_86.right R := by
  rintro ⟨hJ, hpi, hb, hacc⟩
  exact T_101622 (R := Rᵐᵒᵖ)
    ⟨P_21.symmetric hJ, P_51.symmetric hpi, hb, RingProperty.right_op_of_left R hacc⟩

end DartLean
