module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_1.Def

@[expose] public section

/-! # `LOG_000651`: commutative CS rings are quasi-continuous

In a commutative ring `Re ⊓ Rf = 0` forces `e * f = 0`, so `e + f` is idempotent and
`Re ⊔ Rf = R(e + f)` is a direct summand. -/

namespace DartLean

variable {R : Type*} [Ring R]

theorem isC3Ring_of_comm (hc : P_1 R) : IsC3Ring R := by
  have hc' : ∀ x y : R, x * y = y * x := fun x y => hc.is_comm.comm x y
  intro e f he hf hef
  have h0 : e * f = 0 := by
    have : e * f ∈ Ideal.span {e} ⊓ Ideal.span {f} :=
      ⟨by rw [hc']; exact Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self e),
        Ideal.mul_mem_left _ e (Ideal.mem_span_singleton_self f)⟩
    rwa [hef] at this
  have h0' : f * e = 0 := by rw [hc', h0]
  have hw : IsIdempotentElem (e + f) := by
    change (e + f) * (e + f) = e + f
    rw [mul_add, add_mul, add_mul, he.eq, hf.eq, h0, h0', add_zero, zero_add]
  refine ⟨Ideal.span {1 - (e + f)}, ?_⟩
  have hsup : Ideal.span {e} ⊔ Ideal.span {f} = Ideal.span {e + f} := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr
        ⟨e, by rw [mul_add, he.eq, h0, add_zero]⟩)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr
        ⟨f, by rw [mul_add, hf.eq, h0', zero_add]⟩)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Submodule.add_mem_sup (Ideal.mem_span_singleton_self e) (Ideal.mem_span_singleton_self f))
  rw [hsup]
  exact IsIdempotentElem.isCompl_span_singleton_one_sub hw

theorem P_109_left_of_comm (hc : P_1 R) (h : P_110.left R) : P_109.left R := by
  refine ⟨fun I => ?_, isC3Ring_of_comm hc⟩
  by_cases hI : I = ⊥
  · exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, hI.le, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
  · exact h I hI

@[dart_ring_theorem]
theorem T_651 : P_1 R ∧ (P_110.left R ∨ P_110.right R) → P_109.left R ∧ P_109.right R := by
  rintro ⟨hc, h⟩
  have h' : P_110.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  have h9 := P_109_left_of_comm hc h'
  exact ⟨h9, RingProperty.right_of_isMulCommutative hc h9⟩

end DartLean
