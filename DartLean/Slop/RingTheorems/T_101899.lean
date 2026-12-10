module

public import DartLean.Slop.CSContinuous.ContinuousMinSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_101899` — left continuous ∧ simple socle (R) ⟹ left mininjective

**Statement.**  *"ring is continuous on the left AND ring has simple socle on the right ===>
ring is mininjective on the left"* (`T_101899/LOG.yaml`, side codes `2:92 ∧ 3:98 ⟹ 2:179`).

**Proof.**  Let `R k` be a minimal left ideal and `0 ≠ b` with `l(k) ⊆ l(b)`; by
Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Lemma 2.1 (mirrored,
`P_179_left_iff_elementwise`) it suffices to show `b ∈ k R`.  Left continuity gives
(`ContMinSym.exists_mul_mul_eq`, `ContMinSym.isMinElt_of_ann`): `R b` is a minimal left ideal, and
both `k R` and `b R` are minimal right ideals (`R k ⊆ess R e` with `eRe` local, `k J = 0` by
Utumi, so `k x ≠ 0` makes `e x ∉ J`, invertible in `eRe` modulo `J`).  *Simple right socle*
(`ContMinSym.mem_of_P_98_right`): `k R` and `b R` are simple right ideals, so both equal
`soc(R_R)`, hence `b ∈ k R`.

Nicholson–Yousif's book, Prop. 4.3 (for a right min-CS ring, left mininjective ⟺ left
minsymmetric), covers the right-CS step of `T_101898` but not the step left continuous ⟹ left
minsymmetric; no published source stating this rule is known. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101899 : P_92.left R ∧ P_98.right R → P_179.left R := by
  rintro ⟨h92, h98⟩
  refine ContMinSym.P_179_left_of_P_92 h92 fun k b hk hbm hann hkr hb => ?_
  exact ContMinSym.mem_of_P_98_right h98 hk hkr hbm hb

end DartLean
