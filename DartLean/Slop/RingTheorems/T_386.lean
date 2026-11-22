module

public import DartLean.Slop.RingTheorems.T_379
public import DartLean.Slop.RingTheorems.T_387

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000386`: "ring is strongly regular `===>` ring is max ring on the left and right".

`P_12` (strongly regular) is a `SymmetricRingProperty`; `P_75` (V ring) and `P_148` (max ring) are
plain `RingProperty`s carrying DART side code `1` ("on the left and right"), i.e.
`.left R ∧ .right R` per this repo's convention.

**Chain.** `T_379` (`LOG_000379`) gives strongly regular `⟹` V ring on the left and right
(`P_75.left R ∧ P_75.right R`). `T_387` (`LOG_000387`) gives (left-handed) V ring `⟹` max ring,
`P_75.left → P_148.left`; applying it once at `R` and once at `Rᵐᵒᵖ` (where `P_75.left Rᵐᵒᵖ` is
definitionally `P_75.right R` and likewise for `P_148`) supplies both sides of the conclusion. -/
@[dart_ring_theorem]
theorem T_386 : P_12 R → P_148.left R ∧ P_148.right R := by
  intro h
  obtain ⟨hl, hr⟩ := T_379 h
  exact ⟨T_387 hl, T_387 (R := Rᵐᵒᵖ) hr⟩

end DartLean
