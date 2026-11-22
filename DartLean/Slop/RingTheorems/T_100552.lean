module

public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100552` — socle not finitely generated ⟹ nonzero socle

**Proof.**  Elementary, no literature source: the zero ideal is finitely generated (by `∅`), so a
socle that is not finitely generated is not zero.  The same argument applied to `Rᵐᵒᵖ` gives the
right-handed version.
-/

variable {R : Type u} [Ring R]

/-- **T_100552** (matching `T_100552/LOG.yaml`, side codes `¬2 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T_100552 : ¬ P_99.left R → P_100.left R := fun h h0 =>
  h (show (Ring.socle R).FG by rw [h0]; exact Submodule.fg_bot)

/-- **T_100552, mirror** (side codes `¬3 ⟹ 3`): *right socle not finitely generated ⟹ nonzero right
socle*. -/
theorem T_100552_right : ¬ P_99.right R → P_100.right R :=
  T_100552 (R := Rᵐᵒᵖ)

end DartLean
