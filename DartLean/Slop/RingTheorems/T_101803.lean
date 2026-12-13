module

public import DartLean.Slop.RingTheorems.T_101802
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.NCAdicCompletion.Op

@[expose] public section

namespace DartLean

/-! # `T_101803` — top simple ∧ left dual ∧ right semi-Noetherian ⟹ subdirectly irreducible

Take the heart `D` of any simple left type (`DualHeart.exists_heart`); it is a minimal nonzero
two-sided ideal. If `D J = 0` for the Jacobson radical `J`, the ring is subdirectly irreducible by
`DualSI.P_178_of_P_29_of_P_91_left`. Otherwise `D J = D`; right semi-Noetherianity gives a maximal
right submodule of `D`, whose simple quotient is annihilated by `J`, a contradiction.
-/

universe u

open DualHeart
open MulOpposite

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101803 : P_29 R ∧ P_91.left R ∧ P_176.right R → P_178 R := by
  classical
  rintro ⟨h29, h91, h176⟩
  have htop : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hnontrivial : Nontrivial R :=
    (Ideal.Quotient.mk (Ring.jacobson R)).domain_nontrivial
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal R
  have hM : IsCoatom M := hMmax.out
  have hH := DualHeart.H_ne_bot h91 M hM
  obtain ⟨D, hD, hDH, hDright, hDmin⟩ := DualHeart.exists_heart h91 hM hH
  let J : Ideal R := Ring.jacobson R
  let _ : D.IsTwoSided := ⟨fun b hb => hDright _ hb b⟩
  have hDJle : D * J ≤ D := Ideal.mul_le_left
  by_cases hDJbot : D * J = ⊥
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    have hxJ : ∀ j ∈ Ring.jacobson R, x * j = 0 := by
      intro j hj
      have hprod : x * j ∈ D * J := Ideal.mul_mem_mul hx hj
      simpa [J, hDJbot] using hprod
    exact DualSI.P_178_of_P_29_of_P_91_left h29 h91 hx0 hxJ
  · have hDJ : D * J = D := by
      apply le_antisymm hDJle
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDJbot
      exact hDmin x (hDH (hDJle hx)) hx0 (D * J)
        (fun y hy r => Ideal.mul_mem_right r (D * J) hy) hx
    let Dop : Ideal Rᵐᵒᵖ := NCAdicCompletion.opIdeal' D
    let Jop : Ideal Rᵐᵒᵖ := NCAdicCompletion.opIdeal' J
    have hDop : Dop ≠ ⊥ := by
      intro h
      have hD0 : D = ⊥ := by
        ext x
        constructor
        · intro hx
          have hxop : op x ∈ Dop := NCAdicCompletion.mem_opIdeal'.mpr hx
          have hzero : (op x : Rᵐᵒᵖ) = 0 := by simpa [h] using hxop
          exact (by simpa using congrArg unop hzero)
        · intro hx
          have hx0 : x = 0 := (Submodule.mem_bot _).mp hx
          simp [hx0]
      exact hD hD0
    have hright : P_176.left (Rᵐᵒᵖ) := h176
    obtain ⟨N, hND, hNne, hNmax⟩ := hright Dop hDop
    let N' : Submodule Rᵐᵒᵖ (↥Dop) :=
      Submodule.comap (Submodule.subtype Dop) N
    have hcover : N ⋖ Dop := by
      rw [covBy_iff_lt_and_eq_or_eq]
      exact ⟨lt_of_le_of_ne hND hNne, hNmax⟩
    have hquot : IsSimpleModule Rᵐᵒᵖ (Dop ⧸ N') :=
      (covBy_iff_quot_is_simple hND).mp hcover
    let _ : IsSimpleModule Rᵐᵒᵖ (Dop ⧸ N') := hquot
    have hJann : Ring.jacobson (Rᵐᵒᵖ) ≤
        Module.annihilator Rᵐᵒᵖ (Dop ⧸ N') :=
      IsSemisimpleModule.jacobson_le_annihilator Rᵐᵒᵖ (Dop ⧸ N')
    have hJDop : Jop * Dop ≤ N := by
      apply Ideal.mul_le.mpr
      intro q hq d hd
      have hqop : q ∈ Ring.jacobson (Rᵐᵒᵖ) := by
        exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
          (NCAdicCompletion.mem_opIdeal'.mp (by simpa [Jop] using hq))
      have hz := Module.mem_annihilator.mp (hJann hqop)
        (Submodule.Quotient.mk ⟨d, hd⟩)
      have hz' : (Submodule.Quotient.mk ((q • (⟨d, hd⟩ : Dop)) : Dop) : Dop ⧸ N') = 0 := by
        change q • (Submodule.Quotient.mk ⟨d, hd⟩ : Dop ⧸ N') = 0
        exact hz
      have hmemN : (q • (⟨d, hd⟩ : Dop) : Dop) ∈ N' :=
        (Submodule.Quotient.mk_eq_zero N').mp hz'
      change Dop.subtype (q • (⟨d, hd⟩ : Dop)) ∈ N at hmemN
      exact hmemN
    have hDopEq : Dop = Jop * Dop := by
      calc
        Dop = NCAdicCompletion.opIdeal' (D * J) := by simp [Dop, hDJ]
        _ = Jop * Dop := by
          simpa [Jop, Dop] using (NCAdicCompletion.opIdeal'_mul D J)
    have hDopLeN : Dop ≤ N := hDopEq ▸ hJDop
    exact False.elim (hNne (le_antisymm hND hDopLeN))


end DartLean
