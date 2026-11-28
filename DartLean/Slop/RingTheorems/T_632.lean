module

public import DartLean.Slop.RingTheorems.T_100035

@[expose] public section

universe u

namespace DartLean

/-! # `T_632` — semisimple ⟹ right Loewy length 1

DART `LOG_000632`: *"ring is semisimple ===> has Loewy length 1 on the right"* (no citation). This
is one direction of `T_100035` (an `⟺`, whose converse is not derivable from DaRT's base). -/

variable {R : Type u} [Ring R]

/-- DART `LOG_000632` (side codes `0 ⟹ 3`).  `[Nontrivial R]` is needed: the zero ring is
semisimple with Loewy length `0`. -/
@[dart_ring_theorem]
theorem T_632 [Nontrivial R] : P_5 R → loewyLengthLeft Rᵐᵒᵖ = 1 := fun h =>
  (T_100035 (R := Rᵐᵒᵖ)).mp (P_5.symmetric h)

end DartLean
