module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Completion.LinearCompactACCP
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100950` — commutative ∧ linearly compact ∧ ACC on principal ideals ⟹ Noetherian

**Proof** (`DartLean/Slop/Completion/LinearCompactACCP.lean`).  Let `R` be commutative, linearly compact
(discrete topology) with ACC on principal ideals, `J = J(R)`.  By `T_100329` (Wisbauer 41.10:
a linearly compact semi-Noetherian module is Noetherian) it suffices that every nonzero ideal `I`
has a maximal submodule.
1. *Chain property*: `⋂ₙ (K + Aₙ) = K + ⋂ₙ Aₙ` for a descending chain `Aₙ` (LC).
2. *CHAIN*: for `tₙ ∈ J`, `⋂ₙ t₀⋯tₙ₋₁ R = 0`.  For `a` in the intersection, the sets
   `Xₙ = {b | t₀⋯tₙ₋₁ b = a}` are nonempty cosets and `b ↦ tₙ b` maps `Xₙ₊₁` into `Xₙ`; LC gives a
   compatible thread `bₙ = tₙ bₙ₊₁` (Mittag-Leffler).  ACCP stops `b₀R ⊆ b₁R ⊆ ⋯`, so
   `bₙ₊₁ = r tₙ bₙ₊₁`, `bₙ₊₁ = 0` (`1 - r tₙ` is a unit) and `a = 0`.
3. If `I ≠ 0` had no maximal submodule, pick `0 ≠ a ∈ I` and `B` maximal among ideals avoiding
   `a`.  Since `R ⧸ J` is semisimple (LC), a nonzero quotient of `I` is never killed by `J`; so
   inductively there are `tₙ ∈ J` with `t₀⋯tₙ I ⊄ B`.  Maximality of `B` gives
   `a ∈ B + t₀⋯tₙ R` for all `n`, so `a ∈ B + ⋂ₙ t₀⋯tₙ R = B` by 1 and 2: a contradiction.

This avoids injective hulls: the injective hull `E(S)` is replaced by the cyclic module `R ⧸ B`,
whose nonzero submodules all contain `ā`.

**Citation.**  None: searched DaRT's publications (Zelinsky, Brandal, Vámos, Matlis) for the
statement without finding it; this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100950**: *commutative ∧ linearly compact ∧ ACC on principal ideals ⟹ Noetherian*. -/
@[dart_ring_theorem]
theorem T_100950 : P_1 R ∧ P_170.left R ∧ P_88.left R → P_64.left R := by
  rintro ⟨hcomm, hlc, hacc⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hlc : IsLinearlyCompact R R := hlc
  exact isNoetherianRing_iff.mpr (hlc.isNoetherian_of_hasMaxSubmodules
    (LCACCP.hasMaxSubmodules hlc hacc))

/-- **T_100950, right-handed** (the DaRT mirror). -/
theorem T_100950_right : P_1 R ∧ P_170.right R ∧ P_88.right R → P_64.right R := by
  rintro ⟨hcomm, hlc, hacc⟩
  have hc : IsMulCommutative Rᵐᵒᵖ :=
    ⟨⟨fun a b => MulOpposite.unop_injective (hcomm.is_comm.comm b.unop a.unop)⟩⟩
  exact T_100950 (R := Rᵐᵒᵖ) ⟨hc, hlc, hacc⟩

end DartLean
