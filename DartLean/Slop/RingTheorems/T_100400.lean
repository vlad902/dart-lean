module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.RingProperties.P_29.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is top simple `===>` ring is compressible."*

**Citation.**  No published source for the rule was found (`citation: []`).  The key step is the
Morita invariance of the centre, T. Y. Lam, *Lectures on Modules and Rings* (GTM 189, 1999),
(18.41)–(18.42), applied to the bimodule `ₑᵣₑ(eR)_R` of a full idempotent `e` (Example (18.30));
the same computation appears in the proof of S. K. Berberian, *Baer Rings and Baer \*-Rings*, 3.26.

**Proof** (`p144_of_isSimpleRing_quotient_jacobson`, `DartLean/Slop/Matrix/CompressibleRules.lean`).  A
nonzero idempotent `e` is not in `J(R)`, so `ē ≠ 0` in the simple ring `R/J` and
`∑ sᵢ e tᵢ ≡ 1 mod J`; that sum is a unit, so `e` is full.  For a full idempotent,
`cornerCenter_eq_centerCorner_of_sum` gives `Z(eRe) = e Z(R) e` with **no semiprimeness
hypothesis** (sharpening `cornerCenter_eq_centerCorner_of_isFull`).

**Over the entry.**  Same statement.  The proof shows more (not DaRT-expressible): a ring is
compressible at every idempotent `e` for which `ReR` contains a central `u` with `eu = e`; in
particular at every full idempotent. -/
@[dart_ring_theorem]
theorem T_100400 : P_29 R → P_144 R :=
  p144_of_isSimpleRing_quotient_jacobson

end DartLean
