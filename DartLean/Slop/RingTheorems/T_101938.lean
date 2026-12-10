module

public import DartLean.Slop.FPF.BilateralFPFSocleHelpers
public import DartLean.Slop.RingTheorems.T_101704

@[expose] public section

/-! # `T_101938` — left FPF ∧ right FPF ⟹ left simple-injective

**Statement.** *"ring is finitely pseudo-Frobenius on the left AND ring is finitely
pseudo-Frobenius on the right ===> ring is simple-injective on the left"*
(`T_101938/LOG.yaml`). The mirror (right simple-injective) is `T_101938_mirror`.

**Proof.** In a ring that is FPF on both sides the left socle lies in the right socle
(`BilateralFPFSocle.leftSocle_le_right_of_fpf`):
1. left FPF: every nonzero two-sided ideal meeting `Soc(_R R)` contains a minimal two-sided
   ideal (a core-free left complement makes `R/C` faithful and cyclic);
2. right FPF: a minimal two-sided ideal `I ⊆ Soc(_R R)` contains a minimal right ideal
   `V = {h ∈ I : l(s) h = 0}` for a simple left ideal `Rs ⊆ I` (`R/l(Rs)` is semisimple by the
   finite-annihilator lemma on `Rᵐᵒᵖ`, giving an idempotent modulo `l(I)`, and right FPF on
   `R/U` for `U = {h ∈ I : n h ∈ W}` rules out `0 ≠ W ⊊ V`);
3. the core-free complement argument of `T_101704`.
Given `Soc(_R R) ⊆ Soc(R_R)`, the proof of `T_101704` (left FPF and essential right socle)
goes through unchanged (`P_107_left_of_leftSocle_le_right`): its essential-socle hypothesis
was used only to get that inclusion.

Neither hypothesis can be dropped: Page's ring `R_78` and `R_102350` are left FPF and not
right simple-injective, and by the mirror their opposites are right FPF and not left
simple-injective. Only cyclic faithful right modules are used from right FPF.

No published source is known; the proof is this project's own. -/

namespace DartLean

open MulOpposite

universe u

@[dart_ring_theorem]
theorem T_101938 {R : Type u} [Ring R] :
    P_79.left R ∧ P_79.right R → P_107.left R := fun ⟨hL, hR⟩ =>
  P_107_left_of_leftSocle_le_right hL (BilateralFPFSocle.leftSocle_le_right_of_fpf hL hR)

/-- The opposite-ring form. -/
theorem T_101938_mirror {R : Type u} [Ring R] :
    P_79.left R ∧ P_79.right R → P_107.right R := fun ⟨hL, hR⟩ =>
  T_101938 (R := Rᵐᵒᵖ) ⟨hR, (RingProperty.left_iff_right_op R).mp hL⟩

end DartLean
