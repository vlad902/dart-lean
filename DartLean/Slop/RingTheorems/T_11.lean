module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000011`: "ring is Noetherian on the right ===> ring is coherent on the right".

Both `P_64` (Noetherian) and `P_87` (coherent) are plain `RingProperty`s, so per this repo's
left-handed convention the rule is formalized as `P_64.left R → P_87.left R`: `R` left Noetherian
implies every finitely generated *left* ideal is finitely presented as a left `R`-module. DART's
right-handed sentence follows by instantiating at `Rᵐᵒᵖ`.

The proof is the standard one: over a (left) Noetherian ring a finitely generated module is
finitely presented, because the kernel of any presentation is a submodule of a finitely generated
module, hence itself finitely generated. -/
@[dart_ring_theorem]
theorem T_11 : P_64.left R → P_87.left R := by
  dsimp [P_64, P_87]
  intro h
  have : IsNoetherianRing R := h
  exact (P_87_iff R).mp inferInstance

end DartLean
