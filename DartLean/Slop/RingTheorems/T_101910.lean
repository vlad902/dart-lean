module

public import DartLean.Slop.FPF.FPFMininjective
public import DartLean.Slop.Injectivity.RightMininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_101910`: simple right socle and left FPF imply right mininjective

*"ring is simple socle on the right AND ring is finitely pseudo-Frobenius on the left ===> ring is
mininjective on the right"* (`T_101910/LOG.yaml`, side codes `3:98 ∧ 2:79 ⟹ 3:179`).

**Proof** (no published source is known; this is this project's own argument).  Let `kR` be a
minimal right ideal and `r(k) ⊆ r(y)`.  Both `kR` and (if `y ≠ 0`) `yR` lie in the simple right
socle `S`, a two-sided ideal, so `kR = S` and
`x ↦ yx` factors as `δ ∈ Δ = End(S_R)`, a division ring.  With `W` a `Δ`-complement of `Δk`, the
left ideal `K = Rk + W` satisfies `r(K) ⊆ r(S)`, so `R/K` is never a generator; if `y ∉ Rk` it is
also faithful, contradicting left FPF.  Details in `DartLean/Slop/FPF/FPFMininjective.lean`;
right mininjectivity then follows from Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 2.1. -/

@[dart_ring_theorem]
theorem T_101910 : P_98.right R ∧ P_79.left R → P_179.right R := by
  rintro ⟨hsoc, hfpf⟩
  exact RightMin.P_179_right_of_elem fun _ _ hk0 hmin hy =>
    FPFMin.exists_eq_mul hsoc hfpf hk0 hmin hy

end DartLean
