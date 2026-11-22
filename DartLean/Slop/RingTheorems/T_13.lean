module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_88.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000013`: Noetherian ⟹ ACC on principal ideals.

DART states this on the right; following this repo's convention we formalize the left-handed
reading (`P_64.left`/`P_88.left`, i.e. Mathlib's `IsNoetherianRing R = IsNoetherian R R` on left
ideals). The `.right` instance for any concrete ring falls out by instantiating at `Rᵐᵒᵖ`.

With `P_88` phrased as `WellFoundedGT` on the *subtype* of
principal ideals, the statement is a direct consequence of `IsNoetherian.wellFoundedGT` (ACC on
all left ideals) plus `Subtype.wellFoundedGT` (a subtype of a well-founded-`>` order is
well-founded-`>`), with no commutativity or domain hypothesis. -/
@[dart_ring_theorem]
theorem T_13 : P_64.left R → P_88.left R := by
  dsimp [P_64, P_88]
  intro h
  have : WellFoundedGT (Ideal R) := h.wellFoundedGT
  infer_instance

end DartLean
