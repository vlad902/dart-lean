module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000029`: prime ⟹ semiprime.

Both `P_9` (prime) and `P_11` (semiprime) are formalized elementwise: `P_9 R` says
`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`, and `P_11 R` says
`∀ a, (∀ r, a * r * a = 0) → a = 0`. Semiprimeness is therefore literally the `b := a`
instance of primeness, with the resulting `a = 0 ∨ a = 0` collapsed by `Or.elim`.

Both properties are `SymmetricRingProperty`, so `P_9 R`/`P_11 R` apply on both sides at once. -/
@[dart_ring_theorem]
theorem T_29 : P_9 R → P_11 R := by
  dsimp [P_9, P_11]
  intro h a ha
  exact (h a a ha).elim id id

end DartLean
