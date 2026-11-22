module

public import DartLean.Slop.RingProperties.P_165.Def
public import DartLean.Slop.RingTheorems.T_529
public import DartLean.Slop.RingTheorems.T_531

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000530`: *"ring is maximal valuation ring `===>` ring is almost maximal valuation
ring."*

Both `P_164` ("maximal valuation ring") and `P_165` ("almost maximal valuation ring") are
`SymmetricRingProperty`s carrying DART side code `0`, so no sidedness is involved.

**Chain.** `T_531` (`LOG_000531`, `P_171 ∧ P_173 ↔ P_164`) unpacks a maximal valuation ring into
"maximal ring" (`P_171`, commutative + linearly compact) and "valuation ring" (`P_173`). `T_529`
(`LOG_000529`, `P_171 → P_174`) upgrades the maximal-ring half to "almost maximal ring" (`P_174`,
every proper quotient is a maximal ring). Recombining `P_174` with the untouched `P_173` via
`T_532` (`LOG_000532`, `P_174 ∧ P_173 ↔ P_165`) yields exactly `P_165` (almost maximal valuation
ring). -/
@[dart_ring_theorem]
theorem T_530 : P_164 R → P_165 R := by
  intro h
  obtain ⟨hmax, hval⟩ := T_531.mpr h
  exact T_532.mp ⟨T_529 hmax, hval⟩

end DartLean
