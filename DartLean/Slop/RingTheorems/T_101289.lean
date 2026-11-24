module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_113.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_174.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-! # `T_101289` — commutative-only properties imply commutativity

DaRT flags 58 properties as commutative-only, but its rules tie only 24 of them to commutativity
(`P_1`), so `¬P_Y` does not follow on noncommutative rings for the rest. This file gives 16 of
those, one row per property in `T_101289/LOG*.yaml`; for the other 18, commutativity follows from
one of these rows through an existing implication (e.g. regular ⟹ normal, `T_100114`). Each `P_Y`
is built with `SymmetricRingProperty.ofCommRingProperty`, so its first component is commutativity.
-/

/-- Row `LOG.yaml`: `P_113` (Euclidean domain) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289 : P_113 R → P_1 R := fun h => h.1

/-- Row `LOG_2.yaml`: `P_118` (normal) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_2 : P_118 R → P_1 R := fun h => h.1

/-- Row `LOG_3.yaml`: `P_120` (analytically unramified) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_3 : P_120 R → P_1 R := fun h => h.1

/-- Row `LOG_4.yaml`: `P_124` (atomic domain) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_4 : P_124 R → P_1 R := fun h => h.1

/-- Row `LOG_5.yaml`: `P_125` (Jacobson) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_5 : P_125 R → P_1 R := fun h => h.1

/-- Row `LOG_6.yaml`: `P_128` (rad-nil) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_6 : P_128 R → P_1 R := fun h => h.1

/-- Row `LOG_7.yaml`: `P_131` (catenary) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_7 : P_131 R → P_1 R := fun h => h.1

/-- Row `LOG_8.yaml`: `P_133` (Grothendieck) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_8 : P_133 R → P_1 R := fun h => h.1

/-- Row `LOG_9.yaml`: `P_137` (N-1) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_9 : P_137 R → P_1 R := fun h => h.1

/-- Row `LOG_10.yaml`: `P_139` (universally Japanese) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_10 : P_139 R → P_1 R := fun h => h.1

/-- Row `LOG_11.yaml`: `P_141` (J-1) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_11 : P_141 R → P_1 R := fun h => h.1

/-- Row `LOG_12.yaml`: `P_142` (J-0) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_12 : P_142 R → P_1 R := fun h => h.1

/-- Row `LOG_13.yaml`: `P_150` (Henselian local) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_13 : P_150 R → P_1 R := fun h => h.1

/-- Row `LOG_14.yaml`: `P_166` ($h$-local domain) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_14 : P_166 R → P_1 R := fun h => h.1

/-- Row `LOG_15.yaml`: `P_168` (FGC) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_15 : P_168 R → P_1 R := fun h => h.1

/-- Row `LOG_16.yaml`: `P_174` (almost maximal ring) implies commutative. -/
@[dart_ring_theorem]
theorem T_101289_16 : P_174 R → P_1 R := fun h => h.1

end DartLean
