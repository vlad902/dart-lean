module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100619` — uniform (both) ∧ FPF (both) ⟹ simple-injective (both)

**Source.** This project's own proof; a search of DaRT's publications (Faith–Page, Faticoni, Nicholson–Yousif
on FPF and simple-injective rings) found no statement of it.

**Proof** (left-handed, `FPFSimpleInj.P_107_left_of_le`).  Let `Rk` be a minimal left ideal.
1. *Right uniform ⟹ `l(k)` two-sided.*  For `0 ≠ v = s k`, `kR ∩ vR ∋ k a = v b ≠ 0`; if
   `x k = 0` but `x v ≠ 0` then `v ∈ R x v`, so `v b ∈ R x k a = 0`.
2. *Left uniform ⟹ `r(l(k)) = Rk`.*  If `l(k) ⊆ l(b)`, `b ≠ 0`, then `Rb` is minimal and meets
   `Rk`, so `b ∈ Rk`.
3. *Right FPF ⟹ `Rk ⊆ kR`.*  Otherwise `kR` contains no nonzero two-sided ideal, the right module
   `R / kR` is faithful, and its trace `l(k) R = l(k)` is proper.
4. Hence `R` is mininjective at `k` and `r(k)` is two-sided, and
   `FPFSimpleInj.extends_of_minInjective` (left FPF) extends every map onto `Rk`: realise `f` as
   `t ↦ t ξ` in the pushout `R² / {(t, -f t)}`, divide out a complement of `R`, and apply left FPF
   to the resulting f.g. faithful module in which `R` is essential.

No semiperfect, semilocal or chain hypothesis is needed.
-/

variable {R : Type u} [Ring R]

open FPFSimpleInj

/-- **T_100619, left half**: *uniform (both) ∧ FPF (both) ⟹ left simple-injective.* -/
theorem T_100619_left :
    (P_105.left R ∧ P_105.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R :=
  fun ⟨⟨h105l, h105r⟩, h79l, h79r⟩ =>
    P_107_left_of_le h79l h79r (fun _ hk => twoSided_of_uniform_right h105r hk)
      (fun _ hk => mem_span_of_uniform h105l hk)

/-- **T_100619, right half** (the left half for `Rᵐᵒᵖ`). -/
theorem T_100619_right :
    (P_105.left R ∧ P_105.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.right R :=
  fun ⟨⟨h105l, h105r⟩, h79l, h79r⟩ =>
    T_100619_left (R := Rᵐᵒᵖ) ⟨⟨h105r, (RingProperty.left_iff_right_op R).mp h105l⟩, h79r,
      (RingProperty.left_iff_right_op R).mp h79l⟩

/-- **T_100619** (matching `T_100619/LOG.yaml`, side codes `1:105 ∧ 1:79 ⟹ 1:107`):
*uniform (both) ∧ FPF (both) ⟹ simple-injective (both).* -/
@[dart_ring_theorem]
theorem T_100619 :
    (P_105.left R ∧ P_105.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) →
      P_107.left R ∧ P_107.right R :=
  fun h => ⟨T_100619_left h, T_100619_right h⟩

end DartLean
