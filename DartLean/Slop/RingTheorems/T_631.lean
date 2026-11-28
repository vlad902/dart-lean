module

public import DartLean.Slop.RingTheorems.T_100033

@[expose] public section

universe u

namespace DartLean

/-! # `T_631` — not finite right uniform dimension ⟹ right uniform dimension ∞

DART `LOG_000631`: *"ring is not finite uniform dimension on the right ===> has uniform dimension
$\infty$ on the right"* (no citation; by definition). This is one direction of `T_100033` (an `⟺`,
whose converse is not derivable from DaRT's base). -/

variable {R : Type u} [Ring R]

/-- DART `LOG_000631` (side codes `¬3 ⟹ 3`): `T_100033` for `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_631 : ¬ P_85.right R → udim Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  (T_100033 (R := Rᵐᵒᵖ)).mp

end DartLean
