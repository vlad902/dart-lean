module

public import DartLean.Slop.FPF.FPFKaschFiniteTypes

@[expose] public section

universe u

namespace DartLean

/-! # `T_101049` — left FPF ∧ left Kasch ∧ left quasi-duo ⟹ semilocal

**Citation.**  None; no published source is known.

**Proof.**
1. `FPFKaschFT.finite_primSet` (see `T_101048`): a left FPF, left Kasch ring has
   only finitely many left primitive ideals `ann(R ⧸ M)`.
2. *Left quasi-duo*: every maximal left ideal `M` is two-sided, so `ann(R ⧸ M) = M` and
   `R ⧸ ann(R ⧸ M) = R ⧸ M` is simple (`FPFKaschFT.artinian_of_P_96`).  Hence there are only
   finitely many maximal left ideals.
3. `R ⧸ J` embeds in the finite product `∏ R ⧸ M` (`FPFKaschFT.P_24_of_fpf_kasch`).

The mirror `T_101049_right` is the same theorem for
`Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

/-- **T_101049** (side codes `2:79 ∧ 2:81 ∧ 2:96 ⟹ 0:24`): *left FPF ∧ left Kasch ∧ left quasi-duo
⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_101049 : P_79.{u}.left R ∧ P_81.{u}.left R ∧ P_96.left R → P_24 R :=
  fun ⟨hfpf, hK, h96⟩ =>
    FPFKaschFT.P_24_of_fpf_kasch hfpf hK (FPFKaschFT.artinian_of_P_96 h96)

/-- **T_101049, mirror** (side codes `3:79 ∧ 3:81 ∧ 3:96 ⟹ 0:24`). -/
theorem T_101049_right : P_79.{u}.right R ∧ P_81.{u}.right R ∧ P_96.right R → P_24 R :=
  fun ⟨hfpf, hK, h96⟩ =>
    P_24.well_defined (RingEquiv.opOp R).symm
      (P_24.symmetric (T_101049 (R := Rᵐᵒᵖ) ⟨hfpf, hK, h96⟩))

end DartLean
