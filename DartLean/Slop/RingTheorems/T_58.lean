module

public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000058`: "ring is hereditary on the right ⟹ ring is semihereditary on the right".

Both `P_70` (hereditary: *every* ideal is projective) and `P_71` (semihereditary: every *finitely
generated* ideal is projective) are plain (non-symmetric) `RingProperty`s, and DART states this
rule with the same side (`side = 3`, "on the right") on both the hypothesis and the conclusion.
Following this repo's convention we formalize the left-handed reading; the right-handed statement
`P_70.right R → P_71.right R` falls out for free at any call site by instantiating `T_58` at
`R := Rᵐᵒᵖ`, since `P.right S` is by definition `P.left Sᵐᵒᵖ`.

The implication is pure logical weakening — the semihereditary condition is the hereditary
condition restricted to the finitely generated ideals (no commutativity, no Noetherian/finiteness
assumption is used). -/
@[dart_ring_theorem]
theorem T_58 : P_70.left R → P_71.left R := by
  dsimp [P_70, P_71]
  exact fun h I _ => h I

end DartLean
