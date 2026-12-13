module

public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100363` — local and right semi-Noetherian ⟹ right ACC on principal ideals

**Citation:** none (`citation: []`).  No published source is known.

The statement is the entry (`0 ∧ 3 ⟹ 3`), with its mirror `T_100363_left`; semilocal does not
suffice (see the entry).  Proof
(`SemiNoetherianRadical.wellFoundedGT_principal_of_isLocalRing`): in a strictly ascending chain
`R a₀ ⊊ R a₁ ⊊ ⋯` each `aₙ = tₙ aₙ₊₁` with `tₙ` a nonunit, hence `tₙ ∈ J(R)`; a maximal submodule
`M` of `N = ⋃ R aₙ` contains `J(R) • N ∋ aₙ` for all `n`, so `M = N`, a contradiction. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100363` (left-handed form): *local ∧ left semi-Noetherian ⟹ left ACC on
principal ideals*. -/
theorem T_100363_left : P_23 R ∧ P_176.left R → P_88.left R := fun ⟨h23, hP⟩ =>
  haveI : IsLocalRing R := h23
  SemiNoetherianRadical.wellFoundedGT_principal_of_isLocalRing hP

/-- **T_100363** (DaRT side codes `0 ∧ 3 ⟹ 3`): *local ∧ right semi-Noetherian ⟹ right ACC on
principal ideals*. -/
@[dart_ring_theorem]
theorem T_100363 : P_23 R ∧ P_176.right R → P_88.right R := fun ⟨h23, hP⟩ =>
  T_100363_left (R := Rᵐᵒᵖ) ⟨P_23.symmetric h23, hP⟩

end DartLean
