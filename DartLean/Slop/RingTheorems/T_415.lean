module

public import DartLean.Slop.RingTheorems.T_425

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000415`: "ring is uniserial domain on the right `===>` ring is uniserial ring on
the right".

`P_154` ("uniserial domain") is *defined* in `DartLean/Slop/RingProperties/P_154/Def.lean` as
`IsDomain R ∧ P_76.left R` (`P_76` = "uniserial"), which `T_425` (`LOG_000425`) records as the
`Iff.rfl` fact `P_8 R ∧ P_76.left R ↔ P_154.left R`. Instantiating `T_425` at `Rᵐᵒᵖ` and taking the
second component of the forward direction gives exactly this rule's right-handed statement.

The rule is definitional under this repo's encoding
(same remark as `T_425`'s docstring). -/
@[dart_ring_theorem]
theorem T_415 : P_154.right R → P_76.right R := fun h => ((T_425 (R := Rᵐᵒᵖ)).mp h).2

end DartLean
