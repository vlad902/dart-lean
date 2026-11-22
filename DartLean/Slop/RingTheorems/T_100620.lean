module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100620` — right uniform ∧ right quasi-duo ∧ FPF (both) ⟹ right simple-injective

**Source.** This project's own proof; a search of DaRT's publications found no statement of it.

**Proof** (left-handed, `FPFSimpleInj.P_107_left_of_le`).  For a minimal left ideal `Rk`,
`l(k)` is a maximal left ideal, hence two-sided by left quasi-duo.  Left uniformity puts every
`b` with `l(k) ⊆ l(b)` into `Rk` (the minimal left ideal `Rb` meets `Rk`); right FPF gives
`Rk ⊆ kR` (else `R / kR` is faithful with trace `l(k)`).  So `R` is mininjective at `k` with
`r(k)` two-sided, and `FPFSimpleInj.extends_of_minInjective` (left FPF) extends every map
with image `Rk`.
-/

variable {R : Type u} [Ring R]

open FPFSimpleInj

/-- **T_100620, mirror** (side codes `2:105 ∧ 2:96 ∧ 1:79 ⟹ 2:107`): *left uniform ∧ left
quasi-duo ∧ FPF (both) ⟹ left simple-injective.* -/
theorem T_100620_left :
    P_105.left R ∧ P_96.left R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R :=
  fun ⟨h105, h96, h79l, h79r⟩ =>
    P_107_left_of_le h79l h79r (fun _ hk => twoSided_of_P_96_left h96 hk)
      (fun _ hk => mem_span_of_uniform h105 hk)

/-- **T_100620** (matching `T_100620/LOG.yaml`, side codes `3:105 ∧ 3:96 ∧ 1:79 ⟹ 3:107`):
*right uniform ∧ right quasi-duo ∧ FPF (both) ⟹ right simple-injective.* -/
@[dart_ring_theorem]
theorem T_100620 :
    P_105.right R ∧ P_96.right R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.right R :=
  fun ⟨h105, h96, h79l, h79r⟩ =>
    T_100620_left (R := Rᵐᵒᵖ) ⟨h105, h96, h79r, (RingProperty.left_iff_right_op R).mp h79l⟩

end DartLean
