module

public import DartLean.Slop.RingProperties.P_126.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000319`: "ring is Schreier domain ===> ring is normal domain".

**Definitional, not mathematical, under our encoding.** `P_126` (Schreier domain) is formalized
as `P_127 R ∧ (every element is primal)` — i.e. Cohn's definition in the form "integrally
closed domain + pre-Schreier" — so the proof is the projection onto the first conjunct.

The substantive theorem in this area is Cohn's result that a *pre-Schreier*
domain (only the primality/Riesz-interpolation condition) is already integrally closed, which would
make integral closedness redundant in the definition of `P_126`. That theorem is *not* what this
file proves; `P_126` spells the primality condition out by hand. -/
@[dart_ring_theorem]
theorem T_319 : P_126 R → P_127 R := by
  dsimp [P_126, P_127]
  rintro ⟨_, ⟨hcomm, hdom, hic⟩, -⟩
  exact ⟨hcomm, hdom, hic⟩

end DartLean
