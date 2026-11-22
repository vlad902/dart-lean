module

public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_616` — a local right distributive ring is right uniserial

DART `LOG_000616`: *"ring is local AND ring is distributive on the right ===> ring is uniserial
ring on the right"* (`CITE_000727`, `CITE_000728`: A. A. Tuganbaev, *Distributive Modules and
Related Topics*).  Side codes `3` are transcribed literally as `.right`.

Proof (left-handed, `P_76_left_of_P_23_of_P_104_left`): the local half of Jensen's theorem,
`Arithmetical.total_of_isLocalRing`, which holds for left ideals of a noncommutative
local ring.  For `a, b`, distributivity splits `a ∈ Ra ⊓ (R(a+b) ⊔ Rb)` as `pa + ra` with
`pa ∈ R(a+b)`, `ra ∈ Rb`; one of `p`, `r`, `1 - p - r` is a unit, so `a ∈ Rb` or `a ∈ R(a+b)`.
Applying this twice shows `Ra`, `Rb` comparable, hence all left ideals are. -/

variable {R : Type u} [Ring R]

/-- Local ∧ left distributive ⟹ left uniserial. -/
theorem P_76_left_of_P_23_of_P_104_left (h23 : P_23 R) (h : P_104.left R) : P_76.left R := by
  have : IsLocalRing R := h23
  exact Arithmetical.total_of_isLocalRing h

/-- DART `LOG_000616`: *local ∧ right distributive ⟹ right uniserial*. -/
@[dart_ring_theorem]
theorem T_616 : P_23 R ∧ P_104.right R → P_76.right R := fun ⟨h23, h⟩ =>
  P_76_left_of_P_23_of_P_104_left (R := Rᵐᵒᵖ) (P_23.symmetric h23) h

end DartLean
