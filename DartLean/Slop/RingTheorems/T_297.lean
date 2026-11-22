module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingTheorems.T_404
public import DartLean.Slop.RingTheorems.T_405

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000297`: *"ring is Dedekind domain `===>` ring is Prufer domain."*

Both `P_111` ("Dedekind domain") and `P_112` ("Prüfer domain") are `SymmetricRingProperty`s
carrying DART side code `0`, so no sidedness is involved.

**Chain.** `T_405` (`LOG_000405`) gives `P_111 R ↔ P_64.right R ∧ P_153 R`, i.e. a Dedekind
domain is in particular "almost Dedekind" (`P_153`). `T_404` (`LOG_000404`) then turns "almost
Dedekind" directly into `P_112` (Prüfer domain). Composing the forward direction of `T_405` with
`T_404` proves the rule; the Noetherian half (`P_64.right`) produced by `T_405` is simply
discarded. -/
@[dart_ring_theorem]
theorem T_297 : P_111 R → P_112 R := fun h => T_404 (T_405.mp h).2

end DartLean
