module

public import DartLean.Slop.FPF.SqFreeIdealMcCoy
public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.RingTheorems.T_102281

@[expose] public section

universe u

namespace DartLean

/-! # `T_102282` — left quasi-duo ∧ left FPF ⟹ left McCoy

**Proof.** A left quasi-duo ring has all square-zero elements in `J(R)`
(`SquareFreeMcCoy.mem_jacobson_of_P_96_left`, after Yu), and the core result
`FPFSqFree.P_156_left_of_sqZero` shows that a left FPF ring whose square-zero elements lie in
`J(R)` is left McCoy (see `T_102281` for its proof sketch).

This is a corollary of the core result. No published source is known.
-/

variable {R : Type u} [Ring R]

/-- **T_102282**: left quasi-duo ∧ left FPF ⟹ left McCoy. -/
@[dart_ring_theorem]
theorem T_102282 : P_79.{u}.left R ∧ P_96.left R → P_156.left R
  | ⟨h79, h96⟩ =>
    FPFSqFree.P_156_left_of_sqZero h79 (SquareFreeMcCoy.mem_jacobson_of_P_96_left h96)

end DartLean
