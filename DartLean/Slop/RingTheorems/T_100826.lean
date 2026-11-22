module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Divisibility.BeauregardPRI
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100826` — domain ∧ left PIR ∧ right FPF ⟹ right PIR

**Source** (`T_100826/CITE.yaml`): R. A. Beauregard, *Left Ore principal right ideal domains*,
Proc. Amer. Math. Soc. 102 (1988) 459–462, Corollaries 6 and 13 (read in the opposite ring: a
right Ore principal left ideal domain that is bounded on one side is a principal right ideal
domain).

**Proof** (`DartLean/Slop/Divisibility/BeauregardPRI.lean`).  Let `D` be a domain that is a left PID and right
FPF.
1. *Right bounded* (`rightBounded_of_P_79_right`): for `a ≠ 0` every map `D / aD → D` kills `1`
   (it sends `1` to `d` with `d a = 0`), so the cyclic module `D / aD` is not a generator, hence not
   faithful, and its annihilator is a nonzero two-sided ideal inside `aD`.  Hence `D` is right Ore
   (`rightOre_of_rightBounded`), so right Bézout (`exists_gcd`, the symmetry of 2-firs).
2. *Beauregard Prop. 1, mirrored* (`exists_gen_right_of_isFin`): a right ideal containing a
   nonzero *finite* element `a` (`D / Da` of finite length) is principal.
3. *Every nonzero two-sided ideal contains a nonzero finite element* (`exists_fin_inv`, Beauregard
   Cor. 5 / Thm 12 mirrored): Noetherian induction; a maximal left ideal `Dp ⊇ T` gives
   `T ⊆ pD` (Dedekind-finiteness of the left Noetherian ring `D / T`), the largest ideal in `pD` is
   `aD` with `D / aD` a finite subdirect product of simple right modules (`exists_rightAnn`), so `a`
   is finite and invariant, and `T = a T'` with `T' ⊋ T`.
Combining 1–3, every nonzero right ideal contains a nonzero finite element.
-/

open BeauregardPRI

variable {R : Type u} [Ring R]

/-- **T_100826**: a domain that is a left PIR and right FPF is a right PIR. -/
@[dart_ring_theorem]
theorem T_100826 : P_8 R ∧ P_66.left R ∧ P_79.{u}.right R → P_66.right R := by
  rintro ⟨h8, h66, h79⟩
  have : IsDomain R := h8
  have : IsPrincipalIdealRing R := h66
  have hb := rightBounded_of_P_79_right h79
  exact isPrincipalIdealRing_op_of_rightBounded (rightOre_of_rightBounded hb) hb

/-- Mirror of **T_100826**: a domain that is a right PIR and left FPF is a left PIR. -/
theorem T_100826_left : P_8 R ∧ P_66.right R ∧ P_79.{u}.left R → P_66.left R := by
  rintro ⟨h8, h66, h79⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_100826 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_8).mp h8, h66,
      (RingProperty.left_iff_right_op R).mp h79⟩)

end DartLean
