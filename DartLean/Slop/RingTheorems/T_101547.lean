module

public import DartLean.Slop.Duo.DuoRightIdealChains

@[expose] public section

universe u

namespace DartLean

/-! # `T_101547` — left duo ∧ left perfect ⟹ ACC on principal right ideals

**Statement.** *"ring is duo on the left AND ring is perfect on the left ===> ring is ACC principal
on the right"* (`T_101547/LOG.yaml`).

**Proof** (`DartLean/Slop/Duo/DuoRightIdealChains.lean`). Let `J = J(R)`.

1. *Reduction to local rings.* Idempotents of a left duo ring are central, and a left perfect ring
   is semiperfect, so `R` is a finite product of local corners `eᵢ R`, each left duo and left
   perfect. ACC on principal right ideals passes to finite products (`MP_5_P_88` on `Rᵐᵒᵖ`).
2. *Local case.* Suppose `x₀ R ⊊ x₁ R ⊊ ⋯` with `xₙ = xₙ₊₁ rₙ`. No `rₙ` is a unit, so `rₙ ∈ J`.
   `J` is nil. By left duo `xₙ₊₁ rₙ = cₙ xₙ₊₁`; if `cₙ` were a unit then `cₙᵏ xₙ₊₁ = xₙ₊₁ rₙᵏ = 0`
   would give `xₙ₊₁ = 0`, so `cₙ ∈ J`. Then `x₁ = c₁ c₂ ⋯ cₙ xₙ₊₁ ≠ 0` for every `n`, contradicting
   left T-nilpotence of `J`.

Semilocality cannot be dropped (von Neumann regular rings), and left max ring
does not suffice in place of left perfect (`∏ 𝔽₂`).

**Citation.** No published source is known. -/

variable {R : Type u} [Ring R]

/-- **T_101547**: a left duo, left perfect ring has ACC on principal right ideals. -/
@[dart_ring_theorem]
theorem T_101547 : P_84.left R ∧ P_82.left R → P_88.right R := fun ⟨h84, h82⟩ =>
  DuoRC.P_88_right_of_P_84_left_of_P_82_left h84 h82

/-- Mirror of **T_101547**: a right duo, right perfect ring has ACC on principal left ideals. -/
theorem T_101547_mirror : P_84.right R ∧ P_82.right R → P_88.left R := fun ⟨h84, h82⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_101547 (R := Rᵐᵒᵖ) ⟨h84, h82⟩)

end DartLean
