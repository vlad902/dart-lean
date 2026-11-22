module

public import DartLean.Slop.Regular.RegularWeaklyClean

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is `π`-regular `===>` ring is weakly clean."*



**Why it is worth adding.** `LOG_000133` (`PROP_000052 ⟹ PROP_000053`, clean ⟹ weakly clean) is
the *only* active rule concluding `PROP_000053`, so DaRT cannot reach weak cleanness for a ring
that is not clean. That misses exactly the ring that motivated the property: `RING_000070`,
Bergman's ring, is recorded weakly clean (by citation, `CITE_000505`) and recorded *not* clean.
The row is new to the rule base, and it fills the currently blank `PROP_000053` cell of `RING_000082`, `RING_000093`,
`RING_000142` and `RING_000189` — as well as making `RING_000070`'s own cell derivable rather
than merely cited.

**Strengthened past the von Neumann regular version.** The weaker rule would be
`PROP_000014 ⟹ PROP_000053` (von Neumann regular ⟹ weakly clean). What is recorded here is the
`PROP_000046 ⟹ PROP_000053` (π-regular) version instead, which is

* strictly stronger as a DaRT rule — `LOG_000034` already records
  `PROP_000014 ⟹ PROP_000046`, so the proposed row is a consequence of this one, and its
  hypothesis is genuinely weaker (a local ring such as `ℤ_(p)` is clean, hence weakly clean, but
  `p` has no regular power, so weakly clean does *not* conversely imply π-regular and this cannot
  be upgraded to an `⟺`); and
* exactly what the cited source states: Šter's Example 2.7(1) is about π-regular rings, and the
  originally proposed `PROP_000014` form was its `n = 1` special case.

Both are proved in `DartLean/Slop/Regular/RegularWeaklyClean.lean`: `P_53_of_P_46` is the general
statement used below, and `P_53_of_P_14` is kept as an independent, completely explicit
`n = 1` witness (no nilpotency/geometric-series step). -/
@[dart_ring_theorem]
theorem T_100025 (h : P_46 R) : P_53 R := P_53_of_P_46 h

end DartLean
