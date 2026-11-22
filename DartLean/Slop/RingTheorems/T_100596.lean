module

public import DartLean.Slop.RingProperties.P_30.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100596` — semilocal ∧ top simple ⟺ top simple Artinian

**Proof.**  DaRT's own definitions: semilocal (`PROP_000024`) is "`R/J(R)` is Artinian", top
simple (`PROP_000029`) is "`R/J(R)` simple", top simple Artinian (`PROP_000030`) is "`R/J(R)`
simple Artinian".  Literal unfolding, so no citation.  Stated as an iff; the `⟸` direction is
already derivable in DaRT.
-/

/-- **T_100596.** `R` is semilocal and top simple iff `R ⧸ J(R)` is simple Artinian. -/
@[dart_ring_theorem]
theorem T_100596 {R : Type u} [Ring R] : P_24 R ∧ P_29 R ↔ P_30 R :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end DartLean
