module

public import DartLean.Slop.FPF.FPFHullDimension
public import DartLean.Slop.FPF.FPFSocleChainHelpers

@[expose] public section

/-! # `T_102271` — left FPF ∧ right ACC principal ⟹ finite left uniform dimension

**Statement** (`T_102271/LOG.yaml`, side codes `2:79 ∧ 3:88 ⟹ 2:85`): a left FPF ring with ACC
on principal right ideals has finite left uniform dimension.

**Source.** No published statement with these hypotheses is known; the proof combines two
already-formalized lemmas.

**Proof sketch.** `FPFHullDimension.P_85_left_of_no_indep_bilateral` reduces finite left
uniform dimension of a left FPF ring to the absence of an infinite independent family of
nonzero two-sided ideals. `FPFSocle.not_P_88_right_of_indep` rules out such a family using
`P_88.right`: the FPF projection separator on two disjoint two-sided sums produces a strict
ascending chain of principal right ideals from any infinite independent family.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- **T_102271** (matching `T_102271/LOG.yaml`, side codes `2:79 ∧ 3:88 ⟹ 2:85`):
*left FPF ∧ ACC on principal right ideals ⟹ finite left uniform dimension.* -/
@[dart_ring_theorem]
theorem T_102271 : P_79.left R ∧ P_88.right R → P_85.left R :=
  fun ⟨h79, h88⟩ =>
    FPFHullDimension.P_85_left_of_no_indep_bilateral h79 fun _ hI h0 hind =>
      FPFSocle.not_P_88_right_of_indep h79 hI h0 hind h88

/-- The mirror: *right FPF ∧ ACC on principal left ideals ⟹ finite right uniform dimension.* -/
theorem T_102271_right : P_79.right R ∧ P_88.left R → P_85.right R :=
  fun ⟨h79, h88⟩ => T_102271 (R := Rᵐᵒᵖ) ⟨h79, RingProperty.right_op_of_left R h88⟩

end DartLean
