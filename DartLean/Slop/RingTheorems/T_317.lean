module

public import DartLean.Slop.RingTheorems.T_287
public import DartLean.Slop.RingTheorems.T_361

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000317`: *"ring is regular local ===> ring is Gorenstein"*.

`P_115`/`P_121` are both `SymmetricRingProperty`s (`commutative_only`/`symmetric` true in DART,
`variety = 0`), applied directly to `R`.

Chained through `P_129` ("local complete intersection"): `T_287` (`LOG_000287`, regular local
`===>` local complete intersection) gives `P_129 R`, then `T_361` (`LOG_000361`, local complete
intersection `===>` Gorenstein AND local) gives `P_121 R ∧ P_23 R`, of which we keep only the
Gorenstein half. -/
@[dart_ring_theorem]
theorem T_317 : P_115 R → P_121 R := fun h ↦ (T_361 (T_287 h)).1

end DartLean
