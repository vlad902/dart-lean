module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100416` — a V ring is simple-injective (same side)

**Citation** (`T_100416/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, GTM 189,
Springer (1999), (3.75) (Villamayor): `R` is a V ring iff every simple module is injective.  We use
the direction "V ring ⟹ simple modules injective" (`P75.baer_of_simple`): the simple image of a
map `T → R` is then injective, so the map extends.

**Statement vs. entry.**  Same as the entry (side 3 ⟹ side 3); the mirror is the left-handed core
`SimpleInjectiveRules.P_107_left_of_P_75_left`.  The cross-side version is false
(`RING_000093`). -/

variable {R : Type u} [Ring R]

/-- **T_100416**: a right V ring is right simple-injective. -/
@[dart_ring_theorem]
theorem T_100416 (h : P_75.right R) : P_107.right R :=
  SimpleInjectiveRules.P_107_left_of_P_75_left (R := Rᵐᵒᵖ) h

end DartLean
