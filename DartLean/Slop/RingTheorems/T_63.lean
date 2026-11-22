module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_37.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000063`: "ring is domain ===> ring is strongly connected".

In a domain the only idempotents are `0` and `1`: from `e * e = e` we get
`e * (e - 1) = 0`, and a domain has no zero divisors. -/
@[dart_ring_theorem]
theorem T_63 : P_8 R → P_37 R := by
  dsimp [P_8, P_37]
  intro hd e he
  have := hd
  have h : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end DartLean
