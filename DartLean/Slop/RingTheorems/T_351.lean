module

public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000351` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is N-1 `===>` ring is domain"*.

Both `PROP_000137` (N-1) and `PROP_000008` (domain) carry side code `0` and are
`SymmetricRingProperty`s, so no sidedness bookkeeping is needed.

The implication is true by definition in this repo: `P_137` spells the N-1 condition as
*"`R` is a commutative domain and the integral closure of `R` in `FractionRing R` is a finitely
generated `R`-module"*, following DART's own definition of N-1 (which is only stated for
domains — the notion "integral closure in the quotient field" presupposes a domain). So the
domain half is simply the first conjunct. -/
@[dart_ring_theorem]
theorem T_351 : P_137 R → P_8 R := by
  dsimp only [P_137, P_8, SymmetricRingProperty.ofCommRingProperty]
  rintro ⟨_, hdom, -⟩
  exact hdom

end DartLean
