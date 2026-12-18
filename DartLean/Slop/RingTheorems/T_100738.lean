module

public import DartLean.Slop.FPF.FPFQuotRing
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100738` — right FPF ∧ finite right u.dim ∧ left ACC on annihilators ⟹ two-sided Ore

"ring is finitely pseudo-Frobenius on the right AND ring is finite uniform dimension on the right
AND ring is ACC annihilator on the left ===> ring is Ore ring on the left and right"

**Source** (`T_100738/CITE.yaml`, `T_100738/CITE_2.yaml`): T. G. Faticoni, *Localization in
finite dimensional FPF rings*, Pacific J. Math. 134 (1988) 79–99, Cor. 4.7 ((d) ⟹ (a)) with
Thm. 4.6 and its proof: a right FPF, right Goldie ring with the ACC on left annihilators has a QF
classical ring of quotients, and its regular elements form an Ore set on both sides.

**Strengthening.**  Faticoni's hypothesis "right Goldie" (`86:3`) enters the proof only through its
first conjunct, finite right uniform dimension, so it is weakened to `85:3`; the ACC on right
annihilators is never used.  The statement as printed is `T_100738_printed`.

Both halves are proved left-handed (hypotheses `79:2`, `85:2`, `89:3`) and mirrored.

**Cross-side half: right Ore** (core `FPFOre.P_94_right_of_P_79_left`, Faticoni Cor. 3.3(c)):

1. (Faticoni 3.3(c), via Thm 2.6 = `FPFDeltaStar.faticoni`.)  Over a left FPF ring of finite left
   uniform dimension, for `s` with `l(s) = 0` and any `r` there are `a, b` with `r a = s b` and
   `l(a) = 0`: take `q ∈ E(_R R)` with `s q = r`; the f.g. module `R + R q` embeds in `R` by
   `θ`; put `a = θ(1)`, `b = θ(q)`.
2. With the ACC on right annihilators, `l(s) = 0` forces `r(s) = 0` (stabilize `r(sⁿ)` and apply
   step 1 to `sᴺ`).  So the regular elements are exactly the elements with `l(s) = 0`, and step 1
   is the right Ore condition for them.

**Same-side half: left Ore** (core `FPFQuotRing.P_94_left_of_P_79_left`, in
`FPF/FPFQuotRing.lean`).  By the cross-side half the classical right quotient ring
`Q = R R⁰⁻¹` exists.

1. `Q ≅ E(_R R)` as left `R`-modules (Faticoni Thm. 4.3), via Faticoni's Thm. 2.6: every f.g.
   submodule of `E` embeds in `R`.  So `Q` is left self-injective.
2. Left self-injectivity makes f.g. right ideals of `Q` right annihilators; the ACC on right
   annihilators of `R` passes to `Q`, so `Q` is right Noetherian, hence QF (Faith; here
   `FaithMixed`), in particular left Kasch.
3. For regular `s` and any `r`, the left ideal `L = (R s : r)` has `r_Q(L) = 0`, so `Q L = Q`
   (Kasch), so every projection of `L` onto an indecomposable summand of `E` is mixed (Thm. 4.6
   (a) ⟹ (c)), so `R` embeds in `L` (Cor. 2.10, `FPFDeltaStar.exists_injective_of_mixedFor`).  The image `t` of `1` is
   regular and `t r ∈ R s`: the left Ore condition.
-/

variable {R : Type u} [Ring R]

/-- **T_100738**: right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ Ore on
both sides. -/
@[dart_ring_theorem]
theorem T_100738 : P_79.{u}.right R ∧ P_85.right R ∧ P_89.left R →
    P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h85, h89⟩ =>
    have h89' := (RingProperty.left_iff_right_op R).mp h89
    ⟨(RingProperty.left_iff_right_op R).mpr
        (FPFOre.P_94_right_of_P_79_left (R := Rᵐᵒᵖ) h79 h85 h89'),
      FPFQuotRing.P_94_left_of_P_79_left (R := Rᵐᵒᵖ) h79 h85 h89'⟩

/-- Mirror of **T_100738**: left FPF ∧ finite left uniform dimension ∧ ACC on right annihilators ⟹
Ore on both sides. -/
theorem T_100738_mirror : P_79.{u}.left R ∧ P_85.left R ∧ P_89.right R →
    P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h85, h89⟩ =>
    ⟨FPFQuotRing.P_94_left_of_P_79_left h79 h85 h89, FPFOre.P_94_right_of_P_79_left h79 h85 h89⟩

/-- **Faticoni 1988, Cor. 4.7 (d) ⟹ (a) with Thm. 4.6**, as printed: right FPF ∧ right Goldie ∧
ACC on left annihilators ⟹ Ore on both sides. -/
theorem T_100738_printed : P_79.{u}.right R ∧ P_86.right R ∧ P_89.left R →
    P_94.left R ∧ P_94.right R := fun ⟨h79, h86, h89⟩ => T_100738 ⟨h79, h86.1, h89⟩

end DartLean
