module

public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_229
public import DartLean.Slop.RingTheorems.T_230

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000324`: "ring is dual on the left and right `<==>` ring is Kasch on the left and
right AND ring is simple-injective on the left and right".

`P_91` (dual), `P_81` (Kasch) and `P_107` (simple-injective) are all plain `RingProperty`s
carrying DART side code `1` ("on the left and right"), i.e. `.left R ∧ .right R` per this repo's
convention.

**Chain.** `T_229` (`LOG_000229`) identifies two-sided dual with "two-sided FI-injective
(`P_108`) AND two-sided Kasch (`P_81`)". `T_159` (`LOG_000159`) upgrades FI-injective to
simple-injective (`P_107`), one-sidedly; applied once at `R` and once at `Rᵐᵒᵖ` it turns the
two-sided FI-injective conjunct into two-sided simple-injective. `T_230` (`LOG_000230`) is the
converse one-sided step (Kasch AND simple-injective `⟹` dual); applied at `R` and `Rᵐᵒᵖ` it
recovers two-sided duality from two-sided Kasch and two-sided simple-injective. -/
@[dart_ring_theorem]
theorem T_324 : (P_91.left R ∧ P_91.right R) ↔
    (P_81.left R ∧ P_81.right R) ∧ (P_107.left R ∧ P_107.right R) := by
  constructor
  · intro h
    obtain ⟨⟨h108l, h108r⟩, h81l, h81r⟩ := T_229.mp h
    exact ⟨⟨h81l, h81r⟩, T_159 h108l, T_159 (R := Rᵐᵒᵖ) h108r⟩
  · rintro ⟨⟨h81l, h81r⟩, h107l, h107r⟩
    exact ⟨T_230 ⟨h81l, h107l⟩, T_230 (R := Rᵐᵒᵖ) ⟨h81r, h107r⟩⟩

end DartLean
