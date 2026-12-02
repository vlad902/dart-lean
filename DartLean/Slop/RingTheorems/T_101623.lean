module

public import DartLean.Slop.ChainConditions.BezoutNilSupports
public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_42

@[expose] public section

/-! # Left Goldie from NI, Bézout, right ACCP and nilpotent radical

NI puts every nilpotent in the Jacobson radical, so the quotient by the
nilpotent Jacobson radical is reduced. Disjoint left ideals give the supports
used to prove that quotient left Goldie, and the nilpotent-kernel theorem gives
left Goldie for the original ring.

No published source was found for this combination of hypotheses.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- The quotient of an NI ring by its nilpotent Jacobson radical is reduced. -/
private theorem isReduced_jacobsonQuotient_of_ni (hJ : P_21 R) (hni : P_33 R) :
    IsReduced (R ⧸ Ring.jacobson R) := by
  constructor
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k, hk⟩ := ha
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  obtain ⟨n, hn⟩ := (hJ : IsNilpotent (Ring.jacobson R))
  have hx : IsNilpotent x := ⟨k * n, by
    rw [pow_mul]
    have hm := Ideal.pow_mem_pow hk n
    rwa [show Ring.jacobson R ^ n = ⊥ from hn, Ideal.mem_bot] at hm⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun r => hni.2.1 x r hx)

/-- Left Goldie under NI, left Bézout, right ACCP, and nilpotent
Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101623 : P_21 R ∧ P_33 R ∧ P_67.left R ∧ P_88.right R →
    P_86.left R := by
  rintro ⟨hJ, hni, hb, hacc⟩
  let N := Ring.jacobson R
  let f := Ideal.Quotient.mk N
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hN (a : R) : f a = 0 ↔ a ∈ N := Ideal.Quotient.eq_zero_iff_mem
  have hk : RingHom.ker f = N := by
    ext x
    exact RingHom.mem_ker.trans (hN x)
  let hred : IsReduced (R ⧸ N) := isReduced_jacobsonQuotient_of_ni hJ hni
  have h11 : P_11 (R ⧸ N) := (T_42.mp (show P_10 (R ⧸ N) from hred)).2
  have h86 := BezoutNilSupports.goldie_left_quotient_of_reduced f hf N hN hJ hb hacc
  exact (BezoutGoldieNilKernel.chainConditions_of_quotient f hf (hk.symm ▸ hJ) hb hacc h11 h86).1

theorem T_101623_mirror : P_21 R ∧ P_33 R ∧ P_67.right R ∧ P_88.left R →
    P_86.right R := by
  rintro ⟨hJ, hni, hb, hacc⟩
  exact T_101623 (R := Rᵐᵒᵖ)
    ⟨P_21.symmetric hJ, P_33.symmetric hni, hb, RingProperty.right_op_of_left R hacc⟩

end DartLean
