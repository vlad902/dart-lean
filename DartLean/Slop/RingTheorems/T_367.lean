module

public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingTheorems.T_396
public import DartLean.RingTheorems.T_397

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000367`: *"ring is complete local `===>` ring is local."*

Both `P_143` ("complete local") and `P_23` ("local") are `SymmetricRingProperty`s carrying DART
side code `0`, so no sidedness is involved.

**Chain.** `T_396` (`LOG_000396`, `P_143 → P_150`) turns a complete local ring into a Henselian
local ring, and `T_397` (`LOG_000397`, `P_150 → P_23`) forgets the Henselian half to recover
plain locality. Composing the two proves the rule directly. -/
@[dart_ring_theorem]
theorem T_367 : P_143 R → P_23 R := fun h => T_397 (T_396 h)

end DartLean
