module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_30.ToInt

@[expose] public section

namespace DartLean

/-- `RING_000030` does not have stable range 1 (`PROP_000027`): the `(1,1)`-entry
`R_30 ↠ ℤ` is a surjective ring hom, and `ℤ` lacks it (witness `5, 26, -5`). -/
@[dart_ring_property]
theorem not_P_27_R_30 : ¬ P_27 R_30 := by
  have key : ∀ s : ℤ, ¬ IsUnit ((5 : ℤ) + s * 26) := by
    intro s hs
    rw [Int.isUnit_iff] at hs
    omega
  refine StableRangeRefute.not_isStableRange1_of_hom R_30.toInt
    (5 : R_30) (26 : R_30) (-5 : R_30) (by norm_num) ?_
  intro s
  rw [map_ofNat, map_ofNat]
  exact key s

end DartLean
