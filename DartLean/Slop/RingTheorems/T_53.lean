module

public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Regular.OreIBN

@[expose] public section

namespace DartLean


variable {R : Type*} [Ring R]

/-- DART `LOG_000053`: a (left) Bezout domain is a (left) Ore domain. Stated per this repo's
left-handed convention (DART states it on the right); `P_68` and `P_69` are both plain
`RingProperty`s, so the right-handed reading follows by instantiating at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_53 : P_68.left R → P_69.left R := by
  dsimp [P_68, P_69]
  rintro ⟨hdom, hbez⟩
  have := hdom
  have := hbez
  refine ⟨hdom, ?_⟩
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, 1, by simp⟩
  · obtain ⟨u, v, hu, huv⟩ :=
      exists_common_left_multiple_of_isBezout r (s : R) (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩

end DartLean
