module

public import DartLean.Slop.Injectivity.FIInjectiveCountable
public import DartLean.RingProperties.P_42.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101344` — countable ∧ left FI-injective ⟹ stably finite

**Proof** (left-handed; this repo's `P_108.left` is FI-injectivity for left ideals):
`FIInjectiveCountable.isStablyFiniteRing` (`Slop/Injectivity/FIInjectiveCountable.lean`).  A
Lawrence-style counting argument (`FIInjectiveCountable.exists_injective_set`) shows that the
injective hull `E` of `_R R` is directly finite (`FIInjectiveCountable.modDF_hull`), and a
directly finite injective hull makes `R` stably finite
(`InjectiveStablyFinite.isStablyFiniteRing_of_modDF`).

Only `|R| < 2^ℵ₀` and the FI condition for countably generated left ideals with cyclic image
are used. -/

variable {R : Type u} [Ring R]

/-- **T_101344** (side codes `0:149 ∧ 2:108 ⟹ 0:42`): *countable ∧ left FI-injective ⟹ stably
finite.* -/
@[dart_ring_theorem]
theorem T_101344 : P_149 R ∧ P_108.left R → P_42 R := fun ⟨h149, h108⟩ =>
  haveI : Countable R := h149
  FIInjectiveCountable.isStablyFiniteRing h108

/-- **T_101344**, mirrored: *countable ∧ right FI-injective ⟹ stably finite.* -/
theorem T_101344_right : P_149 R ∧ P_108.right R → P_42 R := fun ⟨h149, h108⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_101344 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_149).mp h149, h108⟩)

end DartLean
