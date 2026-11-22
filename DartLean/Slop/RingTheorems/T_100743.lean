module

public import DartLean.Slop.RingTheorems.T_100743.FaticoniQF
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingTheorems.T_100738

@[expose] public section

universe u

namespace DartLean

/-! # `T_100743` — right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ right Ore

It is the same-side half of Faticoni's Cor. 4.7; the cross-side half, with the same hypotheses, is
`T_100738`.

**Source** (`T_100743/CITE.yaml`): T. G. Faticoni, *Localization in finite dimensional FPF rings*,
Pacific J. Math. 134 (1988) 79–99, Cor. 4.7 ((d) ⟹ (a)): a right FPF, right Goldie ring with the
ACC on left annihilators has a QF classical right ring of quotients, and (Thm. 4.6) its regular
elements form an Ore set on both sides.

**Proof** (left-handed core `FaticoniQF.P_94_left_of_P_79_left`, mirrored).  Let `R` be left FPF
of finite left uniform dimension with the ACC on right annihilators.  By T_100738 the regular
elements form a right Ore set and `l(a) = 0` already makes `a` regular, so the classical right
quotient ring `Q = R R⁰⁻¹` exists.

1. `Q ≅ E(_R R)` as left `R`-modules (Faticoni Thm. 4.3), via Faticoni's Thm. 2.6: every f.g.
   submodule of `E` embeds in `R`.  So `Q` is left self-injective.
2. Left self-injectivity makes f.g. right ideals of `Q` right annihilators; the ACC on right
   annihilators of `R` passes to `Q`, so `Q` is right Noetherian, hence QF (Faith; here
   `FaithMixed`), in particular left Kasch.
3. For regular `s` and any `r`, the left ideal `L = (R s : r)` has `r_Q(L) = 0`, so `Q L = Q`
   (Kasch), so every projection of `L` onto an indecomposable summand of `E` is mixed (Thm. 4.6
   (a) ⟹ (c)), so `R` embeds in `L` (Cor. 2.10, `FPFDeltaStarIdeal`).  The image `t` of `1` is
   regular and `t r ∈ R s`: the left Ore condition.

**Strengthening.**  Faticoni's hypothesis "right Goldie" (`86:3`) enters the proof only through
its first conjunct, finite right uniform dimension, so it is weakened to `85:3`; the ACC on right
annihilators is never used.  Faticoni's statement as printed (Ore on both sides) is
`T_100743_printed`.
-/

variable {R : Type u} [Ring R]

/-- **T_100743**: right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ right Ore. -/
@[dart_ring_theorem]
theorem T_100743 : P_79.{u}.right R ∧ P_85.right R ∧ P_89.left R → P_94.right R :=
  fun ⟨h79, h85, h89⟩ => FaticoniQF.P_94_left_of_P_79_left (R := Rᵐᵒᵖ) h79 h85
    ((RingProperty.left_iff_right_op R).mp h89)

/-- Mirror of **T_100743**: left FPF ∧ finite left uniform dimension ∧ ACC on right annihilators ⟹
left Ore. -/
theorem T_100743_left : P_79.{u}.left R ∧ P_85.left R ∧ P_89.right R → P_94.left R :=
  fun ⟨h79, h85, h89⟩ => FaticoniQF.P_94_left_of_P_79_left h79 h85 h89

/-- **Faticoni 1988, Cor. 4.7 (d) ⟹ (a) with Thm. 4.6**, as printed: right FPF ∧ right Goldie ∧
ACC on left annihilators ⟹ Ore on both sides (T_100738 and T_100743). -/
theorem T_100743_printed : P_79.{u}.right R ∧ P_86.right R ∧ P_89.left R →
    P_94.left R ∧ P_94.right R := fun ⟨h79, h86, h89⟩ =>
  ⟨T_100738 ⟨h79, h86.1, h89⟩, T_100743 ⟨h79, h86.1, h89⟩⟩

end DartLean
