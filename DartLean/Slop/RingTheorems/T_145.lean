module

public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_16.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000145`: "ring is fully prime ===> ring is fully semiprime".

Both properties quantify over the same proper two-sided ideals `I`, asking respectively that
`R ⧸ I` be a prime ring (`P_9`) or a semiprime ring (`P_11`). Elementwise, prime says
`a R b = 0 → a = 0 ∨ b = 0` and semiprime says `a R a = 0 → a = 0`, so the latter is just the
former specialized to `b = a`. -/
@[dart_ring_theorem]
theorem T_145 : P_17 R → P_16 R := by
  dsimp [P_17, P_16]
  intro h I hI a ha
  exact (h I hI a a ha).elim id id

end DartLean
