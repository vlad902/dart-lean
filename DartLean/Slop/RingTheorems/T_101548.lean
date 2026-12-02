module

public import DartLean.Slop.Duo.DuoRightIdealChains

@[expose] public section

universe u

namespace DartLean

/-! # `T_101548` — left duo ∧ left max ring ⟹ right semi-Noetherian

**Statement.** *"ring is duo on the left AND ring is max ring on the left ===> ring is
semi-Noetherian on the right"* (`T_101548/LOG.yaml`).

**Proof** (`DartLean/Slop/Duo/DuoRightIdealChains.lean`). Let `J = J(R)`.

1. Left duo implies left quasi-duo (`T_111`), so Yu's theorem (`T_100303`) gives `J` left
   T-nilpotent and `R ⧸ J` von Neumann regular, and `R ⧸ J` is reduced (Yu, Cor. 2.4). So
   `R ⧸ J` is strongly regular, hence a right max ring (`T_386`).
2. *Transport.* For `x ∈ R` and `b ∈ J` there is `c' ∈ J` with `x b = c' x`. Left duo gives
   `x b = c x`; with `bᵏ = 0`, `cᵏ⁺¹ x = x bᵏ⁺¹ = 0`. Strong regularity gives `c̄ = w̄ c̄ᵏ⁺¹`,
   and `c' = c - w cᵏ⁺¹ ∈ J` has `c' x = c x`.
3. Let `I ≠ 0` be a right ideal. If `I J = I` then `I ⊆ J I` by step 2, so the left ideal
   `M = R I ≠ 0` has `J M = M`, impossible for a left T-nilpotent `J`. So `I J ≠ I`.
4. `I ⧸ I J` is a nonzero right `R ⧸ J`-module, so it has a maximal submodule, whose preimage is a
   maximal submodule of `I`.

This also covers left duo ∧ left perfect, since left perfect rings are left max rings. Left
duo cannot be weakened to left quasi-duo (the rule then fails).

**Citation.** No published source is known. -/

variable {R : Type u} [Ring R]

/-- **T_101548**: a left duo, left max ring is right semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101548 : P_84.left R ∧ P_148.left R → P_176.right R := fun ⟨h84, h148⟩ =>
  DuoRC.P_176_right_of_P_84_left_of_P_148_left h84 h148

/-- Mirror of **T_101548**: a right duo, right max ring is left semi-Noetherian. -/
theorem T_101548_mirror : P_84.right R ∧ P_148.right R → P_176.left R := fun ⟨h84, h148⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_101548 (R := Rᵐᵒᵖ) ⟨h84, h148⟩)

end DartLean
