module

public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.RingProperties.P_53.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000133`: "ring is clean ===> ring is weakly clean".

`P_52` (clean) says every `a` is `e + u` with `e` idempotent and `u` a unit; `P_53`
(weakly clean) only asks for `a - e - u ∈ (1 - e) * R * a`. A clean decomposition
makes `a - e - u = 0`, so the witness `r = 0` works and the containment is trivial. -/
@[dart_ring_theorem]
theorem T_133 : P_52 R → P_53 R := by
  dsimp [P_52, P_53]
  intro h a
  obtain ⟨e, u, he, hu, ha⟩ := h a
  exact ⟨e, u, 0, he, hu, by rw [ha]; simp⟩

end DartLean
