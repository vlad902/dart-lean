module

public import DartLean.Slop.Rings.R_89.Def
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.RingProperties.P_64.Def

@[expose] public section

/-! # `R_89`: ring-property facts

Proofs of `P_m` facts about `R_89` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_89 : P_1 R_89 := by
  dsimp [P_1, R_89]
  infer_instance

end

section

/-- **`PROP_000064` (Noetherian) on the left for `RING_000089`.** -/
@[dart_ring_property]
theorem P_64_left_R_89 : P_64.left R_89 := by
  dsimp [P_64]
  infer_instance

/-- **`PROP_000064` (Noetherian) on the right for `RING_000089`**, transported from
`P_64_left_R_89` by commutativity. -/
@[dart_ring_property]
theorem P_64_right_R_89 : P_64.right R_89 :=
  have hcomm : IsMulCommutative R_89 := P_1_R_89
  RingProperty.right_of_isMulCommutative hcomm P_64_left_R_89

end

section

/-- `ℚ[x, y]/(x² − y³) = ℚ[t², t³]` is excellent: a finitely generated algebra over a field
(`P_136_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_89 : P_136 R_89 :=
  P_136_of_finiteType_field R_89 R_89_finiteType

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000089` (`ℚ[x,y]/(x²-y³)`):
it is modelled as a subalgebra of the countable ring `ℚ[t]`. -/
@[dart_ring_property]
theorem P_149_R_89 : P_149 R_89 := by
  dsimp [P_149]
  infer_instance

end

end DartLean
