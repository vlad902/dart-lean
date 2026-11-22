module

public import DartLean.Slop.FPF.FPFKaschHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100644` — top simple Artinian ∧ left FPF ∧ nonzero right socle ⟹ left self-injective

**Citation.**  None: this project's own proof.

**Proof** (`FPFKasch.injective_of_P_30_of_P_100_right`).  If `R ⧸ J` is simple Artinian, every
simple right module and every minimal right ideal have annihilator `J`, so over the semilocal ring
`R` they are isomorphic (`MinInjKasch.exists_mem_span_leftAnn_eq`): a nonzero right socle makes `R`
right Kasch (`FPFKasch.P_81_left_of_P_30_of_P_100` at `Rᵐᵒᵖ`).  Then `T_100643` applies.
-/

variable {R : Type u} [Ring R]

/-- **T_100644** (side codes `0:30 ∧ 2:79 ∧ 3:100 ⟹ 2:80`): *top simple Artinian ∧ left FPF ∧
nonzero right socle ⟹ left self-injective.* -/
@[dart_ring_theorem]
theorem T_100644 : P_30 R ∧ P_79.{u}.left R ∧ P_100.right R → P_80.left R :=
  fun ⟨h30, hfpf, h100⟩ => FPFKasch.injective_of_P_30_of_P_100_right hfpf h30 h100

/-- **T_100644, mirror** (side codes `0:30 ∧ 3:79 ∧ 2:100 ⟹ 3:80`). -/
theorem T_100644_right : P_30 R ∧ P_79.{u}.right R ∧ P_100.left R → P_80.right R :=
  fun ⟨h30, hfpf, h100⟩ => FPFKasch.injective_of_P_30_of_P_100_right (R := Rᵐᵒᵖ) hfpf
    (P_30.symmetric h30) (P_100.well_defined (RingEquiv.opOp R) h100)

end DartLean
