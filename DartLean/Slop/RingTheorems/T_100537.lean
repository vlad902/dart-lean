module

public import DartLean.Slop.Socle.VRingCountable
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100537` — a countable right V ring is stably finite

There is no literature citation: the argument is this project's.

**Proof** (`VRingCountable.isStablyFiniteRing_of_countable_of_P_75_left`, left-handed).  If
`x y = 1 ≠ y x`, the idempotents `eₙ = yⁿ (1 - y x) xⁿ` are pairwise orthogonal.  A simple module
`X = R ⧸ 𝔪` with `(1 - y x) X ≠ 0` is injective (V ring), so every family `ξₙ ∈ eₙ X` is
`(eₙ ξ)` for one `ξ ∈ X`; each `eₙ X ≠ 0`, so `Set ℕ ↪ X`, while `X` is countable — Cantor.
`Mₙ(R)` is again countable and V (`MP_2_P_75`).
-/

variable {R : Type u} [Ring R]

/-- **T_100537** (side codes `0 ∧ 3 ⟹ 0`): *countable ∧ right V ring ⟹ stably finite*. -/
@[dart_ring_theorem]
theorem T_100537 : P_149 R ∧ P_75.right R → P_42 R := by
  rintro ⟨hc, hV⟩
  have : Countable R := hc
  have : Countable Rᵐᵒᵖ := Countable.of_equiv _ MulOpposite.opEquiv
  have h : IsStablyFiniteRing Rᵐᵒᵖ :=
    VRingCountable.isStablyFiniteRing_of_countable_of_P_75_left (R := Rᵐᵒᵖ) hV
  exact (SymmetricRingProperty.symmetric_iff R P_42).mpr h

/-- Mirror of **T_100537** (side codes `0 ∧ 2 ⟹ 0`): *countable ∧ left V ring ⟹ stably finite*. -/
theorem T_100537_left : P_149 R ∧ P_75.left R → P_42 R := by
  rintro ⟨hc, hV⟩
  have : Countable R := hc
  exact VRingCountable.isStablyFiniteRing_of_countable_of_P_75_left hV

end DartLean
