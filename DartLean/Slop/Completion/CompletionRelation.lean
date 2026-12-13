module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.NCAdicCompletion.Uniserial
public import DartLean.Slop.NCAdicCompletion.Op

@[expose] public section

/-! # `CompletionOf` and `MP_13`

A property with `MP_13` moves from `B` to an `I`-adic completion `A` of `B`
(`CompletionOf.left_of_MP_13`). Completion commutes with opposite rings (`CompletionOf.op`, from
`NCAdicCompletion.opRingEquiv`), so it moves on the right side too
(`CompletionOf.right_of_MP_13`). -/

universe u

namespace DartLean

namespace CompletionOf

variable {P : RingProperty.{u}} {A B : Type u} [Ring A] [Ring B]

theorem left_of_MP_13 (hP : MP_13.{u} P) (h : CompletionOf A B) (hB : P.left B) : P.left A := by
  obtain ⟨I, _, hI, ⟨e⟩⟩ := h
  exact P.well_defined e.symm (hP I hI hB)

/-- The completion of a commutative ring is commutative. -/
theorem isMulCommutative (h : CompletionOf A B) (hB : IsMulCommutative B) : IsMulCommutative A := by
  obtain ⟨I, _, -, ⟨e⟩⟩ := h
  have hC := NCAdicCompletion.Uniserial.isMulCommutative I hB
  exact ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, hC.is_comm.comm])⟩⟩

/-- Completion commutes with opposite rings: an `I`-adic completion of `B` is, after `op`, the
`Iᵒᵖ`-adic completion of `Bᵐᵒᵖ`. -/
theorem op (h : CompletionOf A B) : CompletionOf Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨I, _, hI, ⟨e⟩⟩ := h
  exact ⟨NCAdicCompletion.opIdeal' I, inferInstance, NCAdicCompletion.opIdeal'_ne_top hI,
    ⟨(RingEquiv.op e).trans (NCAdicCompletion.opRingEquiv I)⟩⟩

theorem right_of_MP_13 (hP : MP_13.{u} P) (h : CompletionOf A B) (hR : P.right B) :
    P.right A :=
  left_of_MP_13 hP h.op hR

end CompletionOf

end DartLean
