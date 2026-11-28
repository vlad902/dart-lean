module

public import DartLean.Slop.RingTheorems.T_100032

@[expose] public section

universe u

namespace DartLean

/-! # `T_630` — right uniform ⟹ right uniform dimension 1

DART `LOG_000630`: *"ring is uniform on the right ===> has uniform dimension 1 on the right"*
(`CITE_000739`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999), Definition
(6.2) and the remark following it, p. 209). This is one direction of `T_100032` (an `⟺`, whose
converse is not derivable from DaRT's base). -/

variable {R : Type u} [Ring R]

/-- DART `LOG_000630` (side codes `3 ⟹ 3`): `T_100032` for `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_630 : P_105.right R → udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  (T_100032 (R := Rᵐᵒᵖ)).mp

end DartLean
