module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A (left) **Ikeda–Nakayama** ring satisfies condition (4) of Nicholson–Yousif,
*Quasi-Frobenius Rings*, Theorem 6.31: whenever two left ideals `P`, `Q` meet in `0`, their right
annihilators already add up to `R`.

This is the whole content of DART's `LOG_000158` beyond the general continuity theory: the IN
identity `r(P ⊓ Q) = r(P) + r(Q)` applied at `P ⊓ Q = ⊥`, where `r(⊥) = R ∋ 1`, is literally
`IsAnnSplitRing`.  (`P_106` states the IN identity elementwise at a point `a`; take `a = 1`.) -/
theorem isAnnSplitRing_of_p106 (h : P_106.left R) : IsAnnSplitRing R := by
  intro P Q hPQ
  refine (h P Q 1).mp fun x hx => ?_
  rw [disjoint_iff] at hPQ
  rw [hPQ, Submodule.mem_bot] at hx
  rw [hx, zero_mul]

/-- DART `LOG_000158`: *"ring is Ikeda-Nakayama on the right ===> ring is quasi-continuous on the
right"* — Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, **Theorem 6.32** (whose proof is
Theorem 6.31 (4) ⟹ (1), transcribed in `DartLean/Slop/CSContinuous/Continuous.lean`).

Both `P_106` (Ikeda–Nakayama) and `P_109` (quasi-continuous) are formalized on the **left** per this
repository's left-handed convention —
`P_106.left R` is "the right annihilator of an intersection of
two *left* ideals is the sum of their right annihilators", `P_109.left R` is left quasi-continuity
— so DART's right-handed sentence relabels mechanically to `.left` on both sides and is this
theorem instantiated at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_158 : P_106.left R → P_109.left R := fun h => p109_of_annSplit (isAnnSplitRing_of_p106 h)

end DartLean
