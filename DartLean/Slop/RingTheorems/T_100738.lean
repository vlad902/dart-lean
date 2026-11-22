module

public import DartLean.Slop.FPF.FPFOreHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100738` — right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ left Ore

**Source** (`T_100738/CITE.yaml`): T. G. Faticoni, *Localization in finite dimensional FPF rings*,
Pacific J. Math. 134 (1988) 79–99.  Cor. 4.7 ((d) ⟹ (a)) with Thm. 4.6 and its proof: a right
FPF, right Goldie ring with the ACC on left annihilators has a classical ring of quotients on both
sides; the first step of the proof (Cor. 3.3(c) and the ACC on left annihilators) is that the
regular elements form a left Ore set.

**What is formalized** (left-handed core `FPFOre.P_94_right_of_P_79_left`, mirrored): the
left-Ore half of the printed conclusion, with the hypothesis *right Goldie* (`86:3`) weakened to
*finite right uniform dimension* (`85:3`).  The ACC on right annihilators is never used:

1. (Faticoni 3.3(c), via Thm 2.6 = `FPFDeltaStar.faticoni`.)  Over a left FPF ring of finite left
   uniform dimension, for `s` with `l(s) = 0` and any `r` there are `a, b` with `r a = s b` and
   `l(a) = 0`: take `q ∈ E(_R R)` with `s q = r`; the f.g. module `R + R q` embeds in `R` by
   `θ`; put `a = θ(1)`, `b = θ(q)`.
2. With the ACC on right annihilators, `l(s) = 0` forces `r(s) = 0` (stabilize `r(sⁿ)` and apply
   step 1 to `sᴺ`).  So the regular elements are exactly the elements with `l(s) = 0`, and step 1
   is the right Ore condition for them.

The printed `86:3` (finite right uniform dimension ∧ ACC on right
annihilators) is weakened to `85:3`.  The same-side half of the printed conclusion (`94:3`) is
entry `T_100743` (`DartLean/Slop/RingTheorems/T_100743.lean`), which also states the
printed corollary `T_100743_printed`.
-/

variable {R : Type u} [Ring R]

/-- **T_100738**: right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ left Ore. -/
@[dart_ring_theorem]
theorem T_100738 : P_79.{u}.right R ∧ P_85.right R ∧ P_89.left R → P_94.left R :=
  fun ⟨h79, h85, h89⟩ => (RingProperty.left_iff_right_op R).mpr
    (FPFOre.P_94_right_of_P_79_left (R := Rᵐᵒᵖ) h79 h85 ((RingProperty.left_iff_right_op R).mp h89))

/-- Mirror of **T_100738**: left FPF ∧ finite left uniform dimension ∧ ACC on right annihilators ⟹
right Ore. -/
theorem T_100738_right : P_79.{u}.left R ∧ P_85.left R ∧ P_89.right R → P_94.right R :=
  fun ⟨h79, h85, h89⟩ => FPFOre.P_94_right_of_P_79_left h79 h85 h89

end DartLean
