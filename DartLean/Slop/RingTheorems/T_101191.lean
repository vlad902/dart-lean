module

public import DartLean.Slop.RingTheorems.T_101191.DistributivePIRight

@[expose] public section

universe u

namespace DartLean

/-! # `T_101191` — a semiprime PI ring distributive on one side is distributive on both

**Source.**  A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer (1998), 9.50(1): a
right or left distributive semiprime ring `A` such that `A/H` is algebraic over its centre for
every minimal prime ideal `H` is distributive.  A prime PI ring is algebraic over its centre
(Posner's theorem).  The same statement is 7.18 of Tuganbaev, *Flat modules and distributive
rings*, J. Math. Sci. 95 (1999).

**Proof formalized** (left-handed, `DistributivePIRight.P_104_right`; this project's own
streamlining of Tuganbaev 9.44 / 9.42 / 9.39).  Let `R` be semiprime, PI and left distributive,
with a multilinear identity of degree `d` and coefficient `1`, and put `N = (d²)!`.
1. `R` is reduced (`T_100188`: nonsingular; `T_224`: distributive ∧ nonsingular ⟹ reduced) and
   right quasi-duo (`T_100482`, via Kaplansky's theorem).
2. *Domains.*  In a left distributive PI domain `D`, `D y^N ⊆ y^N D`: at each maximal left ideal
   `M` the local ring `A_M` of the left quotient division ring is a left chain ring, `y` has a
   central relation of degree `≤ d²`, two terms of it are associates, so `y^k = u⁻¹ c`
   (`u` a unit of `A_M`, `c` central) and `A_M y^N ⊆ y^N A_M`; hence `y^{-N} r y^N ∈ ⋂ A_M = D`.
3. *Right comparability.*  At a maximal left ideal `M` of `R`, with `D = R/H_M` (`H_M` the
   kernel of `R → A_M`, completely prime): Stephenson's criterion for `a^N` and `a^{N-1} b'`
   (`b a^N = a^N b'`) and step 2 give `β ∉ M` with `b β ∈ a R` or `α ∉ M` with `a α ∈ b R`.
4. *Right local–global.*  The right ideal `(bR : a) + (aR : b)` meets the complement of every
   maximal left ideal; maximal right ideals are two-sided (step 1), so it is `R`.  This is
   Stephenson's criterion for right distributivity (`T_227.distributive_of_criterion` in `Rᵐᵒᵖ`).
∎ -/

variable {R : Type u} [Ring R]

/-- **T_101191, mirror** (side codes `0:11 ∧ 0:51 ∧ 2:104 ⟹ 3:104`): semiprime ∧ PI ∧ left
distributive ⟹ right distributive. -/
theorem T_101191_mirror : P_11 R ∧ P_51 R ∧ P_104.left R → P_104.right R :=
  fun ⟨h11, h51, hd⟩ => DistributivePIRight.P_104_right h11 h51 hd

/-- **T_101191** (matching `T_101191/LOG.yaml`, side codes `0:11 ∧ 0:51 ∧ 3:104 ⟹ 2:104`):
*semiprime ∧ PI ∧ right distributive ⟹ left distributive.* -/
@[dart_ring_theorem]
theorem T_101191 : P_11 R ∧ P_51 R ∧ P_104.right R → P_104.left R := fun ⟨h11, h51, hd⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101191_mirror (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_11).mp h11,
      (SymmetricRingProperty.symmetric_iff' R P_51).mp h51, hd⟩)

end DartLean
