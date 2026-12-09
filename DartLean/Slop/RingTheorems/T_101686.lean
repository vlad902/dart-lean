module

public import DartLean.Slop.FPF.SemicommutativeFPFINHelpers
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101686`: a semicommutative right quasi-duo left FPF ring is left Ikeda-Nakayama

**Proof.**  `⊇` always holds.  Let `I, L` be left ideals, `d` with `(I ∩ L) d = 0`, and
`A = r(I) + r(L)`, a two-sided ideal since `R` is semicommutative.  Put
`T = {t | d t ∈ A}`, a right ideal, and suppose `d ∉ A`, so `T` is proper.  By right
quasi-duo-ness `T` lies in a maximal right ideal `M` which is two-sided, hence a proper left
ideal.  The simultaneous trace lemma (`SemicommFPFIN.eq_top_of_forall_annSum`, with the single
multiplier `f = 1`) says every left ideal containing `T` is `R`: contradiction.

This is this project's own argument; Faith–Page 1984 states no such implication.  Right quasi-duo
is used only to make the proper right ideal `T` lie in a proper left ideal.
-/

namespace SemicommFPFIN

variable {R : Type u} [Ring R]

/-- A semicommutative right quasi-duo left FPF ring is left Ikeda-Nakayama. -/
theorem P_106_left_of_quasiDuo (hsc : P_32 R) (hfpf : P_79.left R)
    (hqd : (P_96 : RingProperty).right R) : P_106.left R := by
  refine P_106_left_of_test hsc hfpf fun I L d hd hA => ?_
  have hT := colonIdeal_ne_top (I := I) (L := L) hA
  obtain ⟨M, hM, hTM⟩ := Ideal.exists_le_maximal _ hT
  -- `M` is two-sided, so it is a proper left ideal of `R`
  let J : Ideal R :=
    { carrier := {p | MulOpposite.op p ∈ M}
      add_mem' := fun {a b} ha hb => by
        change MulOpposite.op (a + b) ∈ M
        rw [MulOpposite.op_add]; exact M.add_mem ha hb
      zero_mem' := by
        change MulOpposite.op (0 : R) ∈ M
        rw [MulOpposite.op_zero]; exact M.zero_mem
      smul_mem' := fun c p hp => by
        change MulOpposite.op (c * p) ∈ M
        have := hqd M hM _ hp (MulOpposite.op c)
        rwa [← MulOpposite.op_mul] at this }
  refine ⟨1, fun _ => 1, J, fun h1 => hM.ne_top ?_, fun p hp => hTM ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have : (1 : R) ∈ J := by rw [h1]; trivial
    simpa [J] using this
  · simpa [mem_colonIdeal] using hp 0

end SemicommFPFIN

variable {R : Type u} [Ring R]

/-- **T_101686** (matching `T_101686/LOG.yaml`, side codes `0 ∧ 2 ∧ 3 ⟹ 2`): *semicommutative ∧
left FPF ∧ right quasi-duo ⟹ left Ikeda-Nakayama*. -/
@[dart_ring_theorem]
theorem T_101686 : P_32 R ∧ P_79.left R ∧ P_96.right R → P_106.left R :=
  fun ⟨h32, h79, h96⟩ => SemicommFPFIN.P_106_left_of_quasiDuo h32 h79 h96

/-- **T_101686, mirror** (side codes `0 ∧ 3 ∧ 2 ⟹ 3`). -/
theorem T_101686_right : P_32 R ∧ P_79.right R ∧ P_96.left R → P_106.right R :=
  fun ⟨h32, h79, h96⟩ => SemicommFPFIN.P_106_left_of_quasiDuo (R := Rᵐᵒᵖ) (P_32.symmetric h32)
    h79 (P_96.well_defined (RingEquiv.opOp R) h96)

end DartLean
