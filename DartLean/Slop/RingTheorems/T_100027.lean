module

public import DartLean.Slop.ChainConditions.CompositionLength

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is division ring `<==>` has composition length 1 on the left."*

**One row, not two.** `PROP_000002` is non-chiral (side `0`) but `DIM_000002` is sided, so the row
is `symmetric: false` and the right-handed mirror is generated automatically
(`mirror_pred` maps `ring_dim_deduced(v,2,n) ↦ ring_dim_deduced(v,3,n)`). That mirror is
`T_100027_op` below, and it is sound precisely because `P_2` is a `SymmetricRingProperty`.

The statement is hypothesis-free over an arbitrary ring and is an `⟺` (`variety: 1`).
`Module.length R R = 1` says exactly that `R` is a simple module over itself, which is
`isSimpleModule_self_iff_isUnit`, i.e. `IsDivisionRing R` on the nose. Nothing external is worth
citing (`citation: []`): the content is `Module.length_eq_one_iff` plus that unfolding.

**The value `1` is exact, not a bound.** The neighbouring reading "`DIM_000002 ≤ 1`" would be
satisfied by the zero ring as well, which is not a division ring; DaRT's dimension atoms are
ground values, so this is the right shape. -/
@[dart_ring_theorem]
theorem T_100027 : P_2 R ↔ Module.length R R = 1 :=
  (length_self_eq_one_iff R).symm

/-- The right-handed row that DaRT generates from `T_100027`'s `symmetric: false`: *"ring is division ring `<==>` has composition length 1 on the right."* DART's *right*
`DIM_000002` value is `Module.length Rᵐᵒᵖ Rᵐᵒᵖ`, and the mirror is sound because `P_2` is a
`SymmetricRingProperty` (`SymmetricRingProperty.symmetric_iff'`). See `T_100027`. -/
theorem T_100027_op : P_2 R ↔ Module.length Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  (SymmetricRingProperty.symmetric_iff' R P_2).trans (length_self_eq_one_iff Rᵐᵒᵖ).symm

end DartLean
