module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Divisibility.BeauregardPRI
public import DartLean.Slop.RingTheorems.T_100737
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100825` — domain ∧ left PIR ∧ left FPF ⟹ right PIR

**Source** (`T_100825/CITE.yaml`): R. A. Beauregard, *Left Ore principal right ideal domains*,
Proc. Amer. Math. Soc. 102 (1988) 459–462, Corollary 13 (read in the opposite ring: a right Ore
principal left ideal domain that is bounded on either side is a principal right ideal domain).

**Proof** (`DartLean/Slop/Divisibility/BeauregardPRI.lean`).  Let `D` be a domain that is a left PID and left
FPF.
1. *Left bounded* (`leftBounded_of_P_79_left`): for `a ≠ 0` every map `D / Da → D` sends `1` to
   some `d` with `a d = 0`, so `D / Da` is not a generator, hence not faithful, and its annihilator
   is a nonzero two-sided ideal inside `Da`.
2. *Right Ore*: a semiprime left FPF ring is right Ore (Burgess 1984, `T_100737_right`).
3. *Every nonzero two-sided ideal contains a nonzero finite invariant element* (`exists_fin_inv`,
   Beauregard Thm 12 mirrored; here proved directly, without Cohn's Prop. 6.2: for a maximal left
   ideal `Dp ⊇ T`, Dedekind-finiteness of the left Noetherian ring `D / T` gives `T ⊆ pD`, so the
   bound of `p` on the right exists and is finite).
4. For `x ≠ 0` take a nonzero ideal `T ⊆ Dx` and a finite invariant `t ∈ T`; `t = r x` and
   invariance give `t ∈ xD`.  So every nonzero right ideal contains a nonzero finite element, and
   is principal by Beauregard's Prop. 1 mirrored (`exists_gen_right_of_isFin`).
-/

open BeauregardPRI

variable {R : Type u} [Ring R]

/-- **T_100825**: a domain that is a left PIR and left FPF is a right PIR. -/
@[dart_ring_theorem]
theorem T_100825 : P_8 R ∧ P_66.left R ∧ P_79.{u}.left R → P_66.right R := by
  rintro ⟨h8, h66, h79⟩
  have : IsDomain R := h8
  have : IsPrincipalIdealRing R := h66
  have h11 : P_11 R := fun a ha => by
    have := ha 1
    rw [mul_one] at this
    exact mul_self_eq_zero.mp this
  exact isPrincipalIdealRing_op_of_leftBounded
    (rightOre_of_P_94_right (T_100737_right ⟨h79, h11⟩)) (leftBounded_of_P_79_left h79)

/-- Mirror of **T_100825**: a domain that is a right PIR and right FPF is a left PIR. -/
theorem T_100825_left : P_8 R ∧ P_66.right R ∧ P_79.{u}.right R → P_66.left R := by
  rintro ⟨h8, h66, h79⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_100825 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_8).mp h8, h66, h79⟩)

end DartLean
