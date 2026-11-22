module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_171.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000522`: "ring is linearly compact on the left or right AND ring is commutative
`<==>` ring is maximal ring".

**Sides.** `PROP_000170` (linearly compact) carries DART side code `4` ("on the left or right"),
which this repo formalizes as the disjunction `P_170.left R ∨ P_170.right R`. `P_1` (commutative) and
`P_171` (maximal ring) are symmetric.

The rule is essentially definitional in this formalization: `P_171` is *defined* (following DART's
own definition of "maximal ring") as `IsMulCommutative R` together with `P_170.left R`, wrapped by
`SymmetricRingProperty.ofCommRingProperty`. The only content is that the left/right disjunction
collapses for a commutative ring: `R ≃+* Rᵐᵒᵖ` via `RingEquiv.toOpposite`, so
`RingProperty.left_iff_right_of_isMulCommutative` turns right linear compactness into left linear
compactness. In the reverse direction the disjunct `P_170.left R` is picked. -/
@[dart_ring_theorem]
theorem T_522 : (P_170.left R ∨ P_170.right R) ∧ P_1 R ↔ P_171 R := by
  dsimp [P_170, P_171, P_1]
  constructor
  · rintro ⟨hlc, hcomm⟩
    refine ⟨hcomm, ?_⟩
    rcases hlc with h | h
    · exact h
    · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P_170) hcomm).mpr h
  · rintro ⟨hcomm, h⟩
    exact ⟨Or.inl h, hcomm⟩

end DartLean
