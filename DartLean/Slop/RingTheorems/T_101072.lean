module

public import DartLean.Slop.FPF.FPFPInjectiveTop
public import DartLean.Slop.RingTheorems.T_101304
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_100348
public import DartLean.Slop.RingTheorems.T_136
public import DartLean.Slop.RingTheorems.T_132

@[expose] public section

universe u

namespace DartLean

/-! # `T_101072` — quasi-duo (L) ∧ FPF (R) ∧ P-injective (R) ⟹ self-injective (R)

The same-side variant is `T_101071`.

**Citation.** None: a search of DaRT's publications and the held FPF / P-injective literature
found no statement of this rule; the proof is this project's own.

**Proof** (left-handed, `FPFPInjTop.injective_of_topStronglyRegular`).  As `T_101071`: quasi-duo on
either side makes `R ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`), and "`R ⧸ J` reduced"
passes to `Rᵐᵒᵖ` (`FPFPInjTop.mem_jacobson_of_mul_self_op`).  Top regular is implied by the other
hypotheses: right FPF ∧ left quasi-duo ⟹ right quasi-continuous (`T_101304`), hence right CS
(`T_157`); with right P-injectivity, right continuous (`T_100348`), so semiregular (`T_136`) and
top regular (`T_132`). -/

variable {R : Type u} [Ring R]

/-- **T_101072, mirror** (`3:96 ∧ 2:79 ∧ 2:95 ⟹ 2:80`). -/
theorem T_101072_left :
    P_96.right R ∧ P_79.{u}.left R ∧ P_95.left R → P_80.left R :=
  fun ⟨h96, h79, h95⟩ => FPFPInjTop.injective_of_topStronglyRegular
    (T_132.mp (T_136 (Or.inl (T_100348_left ⟨h95, T_157 (T_101304 ⟨h79, h96⟩)⟩)))).2
    (fun _ ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inr h96) ha) h79 h95

/-- **T_101072** (matching `T_101072/LOG.yaml`, `2:96 ∧ 3:79 ∧ 3:95 ⟹ 3:80`): "ring is quasi-duo on
the left AND ring is finitely pseudo-Frobenius on the right AND ring is principally injective on
the right ===> ring is self-injective on the right". -/
@[dart_ring_theorem]
theorem T_101072 :
    P_96.left R ∧ P_79.{u}.right R ∧ P_95.right R → P_80.right R :=
  fun ⟨h96, h79, h95⟩ => FPFPInjTop.injective_of_topStronglyRegular (R := Rᵐᵒᵖ)
    (P_31.symmetric (T_132.mp (T_136 (Or.inr
      (T_100348 ⟨h95, T_157 (R := Rᵐᵒᵖ) (T_101304_mirror ⟨h79, h96⟩)⟩)))).2)
    (FPFPInjTop.mem_jacobson_of_mul_self_op
      (fun _ ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inl h96) ha)) h79 h95

end DartLean
