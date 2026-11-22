module

public import DartLean.Slop.FPF.FPFSameSideOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100742` — a reduced right distributive right FPF ring is right Ore

The other side, left Ore, already follows from semiprime ∧ right FPF (T_100737).

**Source.**  None found: this project's proof (same search as T_100741, `T_100741`).

**Proof** (`DartLean/Slop/FPF/FPFSameSideOre.lean`, left-handed).  As for T_100741, it suffices to have the
left Ore condition in the image of `B` in every Pierce stalk, which is a domain
(`FPFSameSideOre.stalk_domain`).  Stephenson's criterion for the left distributive ring `B` gives
`α` with `α c = c' t` and `(1 - α) t = d c`; on the stalk either `α ≠ 0`, or `t = d c` with
`d ≠ 0` (`FPFSameSideOre.stalkOre_of_distrib`).
-/

variable {R : Type u} [Ring R]

/-- Left-handed core of **T_100742**: a reduced left distributive left FPF ring is left Ore. -/
theorem P_94_left_of_P_79_left_of_P_10_of_P_104_left (h79 : P_79.{u}.left R) (h10 : P_10 R)
    (h104 : P_104.left R) : P_94.left R :=
  FPFSameSideOre.P_94_left_of_stalkOre (FPFSameSideOre.P_11_of_isReduced h10) h79 fun 𝔪 h𝔪 =>
    have := h𝔪.isPrime
    FPFSameSideOre.stalkOre_of_distrib 𝔪 h10 h79 h104

/-- **T_100742**: right FPF ∧ reduced ∧ right distributive ⟹ right Ore. -/
@[dart_ring_theorem]
theorem T_100742 : P_79.{u}.right R ∧ P_10 R ∧ P_104.right R → P_94.right R :=
  fun ⟨h79, h10, h104⟩ => P_94_left_of_P_79_left_of_P_10_of_P_104_left (R := Rᵐᵒᵖ) h79
    ((SymmetricRingProperty.symmetric_iff' R P_10).mp h10) h104

/-- Mirror of **T_100742**: left FPF ∧ reduced ∧ left distributive ⟹ left Ore. -/
theorem T_100742_left : P_79.{u}.left R ∧ P_10 R ∧ P_104.left R → P_94.left R :=
  fun ⟨h79, h10, h104⟩ => P_94_left_of_P_79_left_of_P_10_of_P_104_left h79 h10 h104

end DartLean
