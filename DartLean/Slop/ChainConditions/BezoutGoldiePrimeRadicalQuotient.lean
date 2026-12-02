module

public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.ChainConditions.SemisimpleLayerRep
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.Radicals.PrimeRadicalOp
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Socle.MarkovMaxPICoreRing

@[expose] public section

/-! # The prime quotient of a left Bézout left Goldie ring

The semisimple representation of a left Goldie ring has kernel contained in
the prime radical. Its opposite representation transfers right annihilator
ACC and right uniform dimension to the opposite prime quotient. Lanski,
*Nil subrings of Goldie rings are nilpotent*, Canad. J. Math. 21 (1969),
904–907, Theorem 1, gives nilpotence of the prime radical.
-/

namespace DartLean.BezoutGoldieNilKernel

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem P_86_left_quotient_primeRadical (hb : IsBezout R) (hg : P_86.left R) :
    P_86.left (R ⧸ (primeRadical R).asIdeal) := by
  obtain ⟨T, _, hT, φ, hφ⟩ := HullSemisimpleRep.exists_rep_primeRadical hg
  have : IsSemisimpleRing Tᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hT
  let ψ := RingHom.op φ
  have hψ (r : Rᵐᵒᵖ) (hr : ψ r = 0) : r ∈ primeRadical Rᵐᵒᵖ := by
    rw [← op_unop r, op_mem_primeRadical_op_iff]
    exact hφ _ (op_injective hr)
  let : IsBezout R := hb
  have hgold : P_86.right (Rᵐᵒᵖ ⧸ (primeRadical Rᵐᵒᵖ).asIdeal) :=
    ⟨SemisimpleRep.P_85_right_quotient (ψ := ψ) hψ
        (IsBezout.of_surjective (RingEquiv.opOp R).toRingHom (RingEquiv.opOp R).surjective),
      SemisimpleRep.wellFoundedGT_rightAnnihilator (ψ := ψ) hψ⟩
  let q := RingHom.op (Ideal.Quotient.mk (primeRadical R).asIdeal)
  have hq : Function.Surjective q := fun x => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
    exact ⟨op r, congrArg op hr⟩
  have hker : RingHom.ker q = (primeRadical Rᵐᵒᵖ).asIdeal := by
    ext x
    rw [RingHom.mem_ker, TwoSidedIdeal.mem_asIdeal, ← op_unop x, op_mem_primeRadical_op_iff]
    change op (Ideal.Quotient.mk (primeRadical R).asIdeal x.unop) = op 0 ↔ _
    rw [op_inj, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  let e : (Rᵐᵒᵖ ⧸ (primeRadical Rᵐᵒᵖ).asIdeal) ≃+* (R ⧸ (primeRadical R).asIdeal)ᵐᵒᵖ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hq)
  exact (RingProperty.left_iff_right_op _).mpr (P_86.well_defined (RingEquiv.op e) hgold)

/-- A left Bézout, left Goldie ring with right ACCP is a finite product of
semiperfect rings and semiprime left Goldie rings, with crossed Bézout and ACCP
conditions on each factor. -/
theorem exists_ringEquiv_pi_of_leftGoldie (hb : IsBezout R) (hacc : P_88.right R)
    (hg : P_86.left R) :
    ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, Ring (A i)) (_ : R ≃+* ∀ i, A i),
      ∀ i, IsBezout (A i) ∧ P_88.right (A i) ∧
        ((P_11 (A i) ∧ P_86.left (A i) ∧ P_89.right (A i)) ∨ P_25 (A i)) := by
  let N := (primeRadical R).asIdeal
  have hnil := FisherNil.isNilpotent_of_goldie hg N
    (fun _ hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  exact exists_ringEquiv_pi_of_quotient (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
    (by simpa only [Ideal.mk_ker] using hnil) hb hacc MarkovMaxPICore.P_11_quotient_primeRadical
    (P_86_left_quotient_primeRadical hb hg)

end DartLean.BezoutGoldieNilKernel
