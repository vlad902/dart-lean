module

public import DartLean.Slop.CSContinuous.ContinuousMinSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_101900` — left continuous ∧ simple-injective (R) ⟹ left mininjective

**Statement.**  *"ring is continuous on the left AND ring is simple-injective on the right ===>
ring is mininjective on the left"* (`T_101900/LOG.yaml`, side codes `2:92 ∧ 3:107 ⟹ 2:179`).

**Proof.**  Let `R k` be a minimal left ideal and `0 ≠ b` with `l(k) ⊆ l(b)`; by
Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Lemma 2.1 (mirrored,
`P_179_left_iff_elementwise`) it suffices to show `b ∈ k R`.  Left continuity gives
(`ContMinSym.exists_mul_mul_eq`, `ContMinSym.isMinElt_of_ann`): `R b` is a minimal left ideal,
and both `k R` and `b R` are minimal right ideals (`R k ⊆ess R e` with `eRe` local, `k J = 0` by
Utumi, so `k x ≠ 0` makes `e x ∉ J`, invertible in `eRe` modulo `J`). *Right simple-injective*
(`ContMinSym.mem_of_P_107_right`): if `b ∉ k R` then `k R ∩ b R = 0`; the projection
`k R ⊕ b R → k R` has simple image, so it is left multiplication by some `c`: `c k = k`,
`c b = 0`; then `1 - c ∈ l(k) ⊆ l(b)` gives `b = 0`.

No published source is known; the proof is this project's own. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101900 : P_92.left R ∧ P_107.right R → P_179.left R := by
  rintro ⟨h92, h107⟩
  refine ContMinSym.P_179_left_of_P_92 h92 fun k b hk hbm hann hkr hb => ?_
  exact ContMinSym.mem_of_P_107_right h107 hk hkr hann hb

end DartLean
