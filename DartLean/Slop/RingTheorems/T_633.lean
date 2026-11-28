module

public import DartLean.Slop.RingTheorems.T_100029

@[expose] public section

universe u

namespace DartLean

/-! # `T_633` — semiprime ⟹ prime radical zero

DART `LOG_000633`: *"ring is semiprime ===> has prime radical $\{0\}$"* (no citation). This is one
direction of `T_100029` (an `⟺`, whose converse is not derivable from DaRT's base). -/

variable {R : Type u} [Ring R]

/-- DART `LOG_000633` (side codes `0 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_633 : P_11 R → (primeRadical R : Set R) = {0} :=
  T_100029.mpr

end DartLean
