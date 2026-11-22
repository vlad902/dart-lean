module

public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_76.Def


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000070`: "ring is uniserial ring on the right ⟹ ring is Bezout on the right".

Both the hypothesis and the conclusion carry DART's side code 3 ("on the right"), so the rule
is a purely one-sided statement with matching sides. Per this repo's convention we state
the *left*-handed reading (`P_76.left`/`P_67.left`, i.e. Mathlib's `Ideal R = Submodule R R`); the
right-handed form DART actually writes down is `T_70` instantiated at `R := Rᵐᵒᵖ`, since
`P.right S` unfolds to `P.left Sᵐᵒᵖ` by definition.

Mathematically: `P_76.left R` says the lattice of left ideals is a chain. By
`Submodule.fg_induction`, every f.g. ideal is built from principal ideals by finitely many
joins; a join of two comparable ideals is just the larger of the two, so principality is
preserved along the induction. Hence every f.g. ideal is principal, i.e. `IsBezout R`.

The implication holds for an arbitrary ring
(no commutativity, no domain assumption, no `Nontrivial`). -/
@[dart_ring_theorem]
theorem T_70 : P_76.left R → P_67.left R := by
  dsimp [P_76, P_67]
  intro hchain
  refine ⟨fun I hI ↦ ?_⟩
  induction I, hI using Submodule.fg_induction with
  | singleton x => exact ⟨⟨x, rfl⟩⟩
  | sup N₁ N₂ _ _ h₁ h₂ =>
    rcases hchain N₁ N₂ with hle | hle
    · rwa [sup_eq_right.mpr hle]
    · rwa [sup_eq_left.mpr hle]

end DartLean
