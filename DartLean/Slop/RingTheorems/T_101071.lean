module

public import DartLean.Slop.FPF.FPFPInjectiveTop

@[expose] public section

universe u

namespace DartLean

/-! # `T_101071` — top regular ∧ quasi-duo (R) ∧ FPF (R) ∧ P-injective (R) ⟹ self-injective (R)

The quasi-duo-on-the-other-side variant is `T_101072`.

**Citation.** None: a search of DaRT's publications and the held FPF / P-injective literature
found no statement of this rule; the proof is this project's own.

**Proof** (left-handed, `FPFPInjTop.injective_of_topStronglyRegular`).  Quasi-duo (either side)
makes `R ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`), so with top regular `R ⧸ J` is strongly
regular; left P-injectivity gives `J = Z(_R R)`; then `FPFTopSR.injective_of_fpf` (left FPF,
`J = Z`, strongly regular top ⟹ left self-injective). -/

variable {R : Type u} [Ring R]

/-- **T_101071, mirror** (`0:31 ∧ 2:96 ∧ 2:79 ∧ 2:95 ⟹ 2:80`). -/
theorem T_101071_left :
    P_31 R ∧ P_96.left R ∧ P_79.{u}.left R ∧ P_95.left R → P_80.left R :=
  fun ⟨h31, h96, h79, h95⟩ => FPFPInjTop.injective_of_topStronglyRegular h31
    (fun _ ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inl h96) ha) h79 h95

/-- **T_101071** (matching `T_101071/LOG.yaml`, `0:31 ∧ 3:96 ∧ 3:79 ∧ 3:95 ⟹ 3:80`): *top regular ∧
right quasi-duo ∧ right FPF ∧ right P-injective ⟹ right self-injective.* -/
@[dart_ring_theorem]
theorem T_101071 :
    P_31 R ∧ P_96.right R ∧ P_79.{u}.right R ∧ P_95.right R → P_80.right R :=
  fun ⟨h31, h96, h79, h95⟩ => T_101071_left (R := Rᵐᵒᵖ) ⟨P_31.symmetric h31, h96, h79, h95⟩

end DartLean
