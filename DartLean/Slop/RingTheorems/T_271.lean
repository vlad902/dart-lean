module

public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_380

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000271`: "ring is semiregular AND ring is strongly connected `===>` ring is local".

`P_50` (semiregular), `P_37` (strongly connected, "the only idempotents are `0` and `1`") and
`P_23` (`IsLocalRing`) are all `SymmetricRingProperty`s (side code `0` on every conjunct), so no
sidedness question arises.

**Chain.** `T_131` (`LOG_000131`) gives semiregular `⟹` exchange (`P_47`); `T_380`
(`LOG_000380`) gives exchange AND strongly connected `⟺` local, under `[Nontrivial R]` (DART's
rule is false for the zero ring, exactly as flagged in `T_380`'s own docstring — a `Nontrivial`
gap, which per this repo's convention needs no separate surfacing). Composing: semiregular gives
exchange via `T_131`, and exchange together with the given strongly-connected hypothesis gives
local via `T_380.mp`. -/
@[dart_ring_theorem]
theorem T_271 [Nontrivial R] : P_50 R ∧ P_37 R → P_23 R := by
  rintro ⟨h50, h37⟩
  exact T_380.mp ⟨T_131 h50, h37⟩

end DartLean
