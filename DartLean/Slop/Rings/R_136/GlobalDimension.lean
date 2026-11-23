module

public import DartLean.Slop.Rings.R_136.P_generated
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.RingTheorems.T_100462

@[expose] public section

/-! # Global dimensions of `RING_000136`

`R_136` is a regular Noetherian ring (`P_116_R_136`, `R_136.isNoetherianRing`), so its global and weak
global dimensions equal its Krull dimension `n` (`T_100053`, `T_100462`); it is commutative, so
the right global dimension is the left one. -/

namespace DartLean

/-- The global dimension of `R_136`: its Krull dimension, `R_136` being regular (`T_100053`). -/
@[dart_ring_fact]
theorem R_136_globalDimension_eq (prm : R_136.Param) : globalDimension.{0} (R_136 prm) = prm.n :=
  (T_100053 (P_116_R_136 prm)).1.trans
    ((ringClassicalKrullDim_eq_ringKrullDim _).trans (R_136.ringKrullDim_eq prm.n))

end DartLean
