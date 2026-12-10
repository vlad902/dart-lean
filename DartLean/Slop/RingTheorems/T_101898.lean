module

public import DartLean.Slop.CSContinuous.ContinuousMinSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_101898` — left continuous ∧ CS (R) ⟹ left mininjective

**Statement.**  *"ring is continuous on the left AND ring is CS on the right ===> ring is
mininjective on the left"* (`T_101898/LOG.yaml`, side codes `2:92 ∧ 3:110 ⟹ 2:179`).

**Proof.**  Let `R k` be a minimal left ideal and `0 ≠ b` with `l(k) ⊆ l(b)`; by Nicholson–Yousif,
*Quasi-Frobenius Rings* (CUP 2003), Lemma 2.1 (mirrored, `P_179_left_iff_elementwise`) it suffices
to show `b ∈ k R`.  Left continuity gives (`ContMinSym.exists_mul_mul_eq`,
`ContMinSym.isMinElt_of_ann`): `R b` is a minimal left ideal, and both `k R` and `b R` are minimal
right ideals (`R k ⊆ess R e` with `eRe` local, `k J = 0` by Utumi, so `k x ≠ 0` makes
`e x ∉ J`, invertible in `eRe` modulo `J`).
*Right CS* (`ContMinSym.mem_of_P_110_right`): `k R ⊆ess f R`, `f² = f`; `(1 - f) k = 0` gives
`b = f b`, so `b R` meets `k R`, and both are simple, so `b ∈ k R`.

Nicholson–Yousif's book, Prop. 4.3, shows that for a right min-CS ring, left mininjective ⟺ left
minsymmetric; this covers the right-CS step of `T_101898` but not the left-continuous ⟹ left
minsymmetric step.  No published source states the rule; the proof is this project's own. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101898 : P_92.left R ∧ P_110.right R → P_179.left R := by
  rintro ⟨h92, h110⟩
  refine ContMinSym.P_179_left_of_P_92 h92 fun k b hk hbm hann hkr hb => ?_
  exact ContMinSym.mem_of_P_110_right h110 hk hann hb

end DartLean
