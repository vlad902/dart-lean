module

public import DartLean.Slop.Distributive.DistributivePiRegularHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101012` — π-regular ∧ left distributive ⟹ right principally injective

**Proof** (`DistribPiReg.exists_eq_mul_of_P_46_of_P_104_left`).  Right P-injectivity is
`l(r(a)) = R a` (Nicholson–Yousif).  As in `T_101011`, `R` is Abelian and every Pierce stalk
`R ⧸ I_𝔪` is a left chain ring with nil radical.  Such a ring satisfies `l(r(a)) = S a`
(`DistribPiReg.ChainNil.exists_eq_mul`): if `r(a) ⊆ r(b)` and `b ∉ S a` then `a = c b` with `c`
nilpotent, and for `k` maximal with `cᵏ b ≠ 0` the element `cᵏ` lies in `r(a) ∖ r(b)`, because
`b cᵏ` is a unit multiple of `cᵏ b`.  Let `r(a) ⊆ r(b)` in `R`.  On a stalk, the right annihilator
of `ā` is the image of `r(a)` (`ā c̄ = 0` gives `a c e = 0` for a central idempotent `e ↦ 1`), so
`b̄ = r̄ ā` there, i.e. `b e = r e a` for a central idempotent `e ∉ 𝔪`.  These local solutions
glue along joins of central idempotents, and compactness of the Boolean spectrum gives `b ∈ R a`.

This contains the local rule "left chain ∧ nil radical ⟹ right P-injective"
(`DistribPiReg.P_95_right_of_P_76_left_of_P_22`), since a left chain ring with nil radical is
π-regular and left distributive.

No citation: this project's own proof.  Searched Tuganbaev,
*Rings Close to Regular* (2002) §32 and the distributive / P-injective papers held; none states
it.
-/

variable {R : Type u} [Ring R]

/-- **T_101012** (matching `T_101012/LOG.yaml`, side codes `0 ∧ 2 ⟹ 3`): *π-regular ∧ left
distributive ⟹ right principally injective*. -/
@[dart_ring_theorem]
theorem T_101012 : P_46 R ∧ P_104.left R → P_95.right R := fun ⟨h46, hd⟩ =>
  DistribPiReg.P_95_right_of_forall_exists_eq_mul fun _ _ hab =>
    DistribPiReg.exists_eq_mul_of_P_46_of_P_104_left h46 hd hab

/-- **T_101012, mirror** (side codes `0 ∧ 3 ⟹ 2`). -/
theorem T_101012_mirror : P_46 R ∧ P_104.right R → P_95.left R := fun ⟨h46, hd⟩ =>
  (RingProperty.left_iff_right_op (P := P_95) R).mpr
    (T_101012 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_46).mp h46, hd⟩)

end DartLean
