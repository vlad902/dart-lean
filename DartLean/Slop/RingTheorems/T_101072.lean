module

public import DartLean.Slop.FPF.FPFPInjectiveTop

@[expose] public section

universe u

namespace DartLean

/-! # `T_101072` — top regular ∧ quasi-duo (L) ∧ FPF (R) ∧ P-injective (R) ⟹ self-injective (R)

The same-side variant is `T_101071`.

**Citation.** None: a search of DaRT's publications and the held FPF / P-injective literature
found no statement of this rule; the proof is this project's own.

**Proof** (left-handed, `FPFPInjTop.injective_of_topStronglyRegular`).  As `T_101071`: quasi-duo on
either side makes `R ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`), and "`R ⧸ J` reduced"
passes to `Rᵐᵒᵖ` (`FPFPInjTop.mem_jacobson_of_mul_self_op`). -/

variable {R : Type u} [Ring R]

/-- **T_101072, mirror** (`0:31 ∧ 3:96 ∧ 2:79 ∧ 2:95 ⟹ 2:80`). -/
theorem T_101072_left :
    P_31 R ∧ P_96.right R ∧ P_79.{u}.left R ∧ P_95.left R → P_80.left R :=
  fun ⟨h31, h96, h79, h95⟩ => FPFPInjTop.injective_of_topStronglyRegular h31
    (fun _ ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inr h96) ha) h79 h95

/-- **T_101072** (matching `T_101072/LOG.yaml`, `0:31 ∧ 2:96 ∧ 3:79 ∧ 3:95 ⟹ 3:80`): *top regular ∧
left quasi-duo ∧ right FPF ∧ right P-injective ⟹ right self-injective.* -/
@[dart_ring_theorem]
theorem T_101072 :
    P_31 R ∧ P_96.left R ∧ P_79.{u}.right R ∧ P_95.right R → P_80.right R :=
  fun ⟨h31, h96, h79, h95⟩ => FPFPInjTop.injective_of_topStronglyRegular (R := Rᵐᵒᵖ)
    (P_31.symmetric h31)
    (FPFPInjTop.mem_jacobson_of_mul_self_op
      (fun _ ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inl h96) ha)) h79 h95

end DartLean
