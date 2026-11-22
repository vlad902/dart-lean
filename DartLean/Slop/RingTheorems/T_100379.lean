module

public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.RingTheorems.T_578
public import DartLean.Slop.RingTheorems.T_470
public import DartLean.Slop.RingTheorems.T_99
public import DartLean.Slop.Completion.LinearCompactSemiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_100379` — an almost maximal ring is a UGP ring

**Citation:** none (`citation: []`); no published statement was identified.  The ingredients are
classical: D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75 (1953) 79–90 (an
extension of linearly compact modules is linearly compact; a linearly compact ring is semilocal),
and H. Bass (a semilocal ring has stable range 1).

The statement is exactly the entry.  Proof: a case split DaRT's engine cannot do.
* `R` a domain: `T_578` (`LOG_000578`, domain ⟹ UGP).
* `R` not a domain: `T_100118_gen` (T_100118, Zelinsky) makes `R` a maximal ring, i.e. linearly
  compact; `p24_of_isLinearlyCompact` makes it semilocal; `T_99` (Bass, `LOG_000099`) gives stable
  range 1; `T_470` (`LOG_000470`) gives UGP on both sides.

It cannot be strengthened to stable range 1: `ℤ` is almost maximal (every proper quotient is
finite) but not of stable range 1. -/

variable {R : Type u} [Ring R]

/-- **T_100379**: an almost maximal ring (`PROP_000174`) is a UGP ring (`PROP_000157`) on both
sides. -/
@[dart_ring_theorem]
theorem T_100379 : P_174 R → P_157.left R ∧ P_157.right R := by
  intro h
  by_cases hd : P_8 R
  · exact T_578 hd
  · obtain ⟨_, hlc⟩ := T_100118 ⟨h, hd⟩
    exact T_470 (T_99 (p24_of_isLinearlyCompact hlc))

end DartLean
