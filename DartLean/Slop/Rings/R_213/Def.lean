module

public import DartLean.Slop.Rings.R_212.Def
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000213`: a power-series ring that is not ACCP

DaRT: *`R = R_{212}[[X]]`.*

`R_212` (`Slop/Rings/R_212/Def.lean`) is DaRT's ACCP ring `K[X, Y]/I` semilocalized at its two
maximal ideals `M`, `Q`; `R_213` is the formal power-series ring over it in one indeterminate.
It introduces no new datum: it reuses `R_212`'s own `R_212.Param`, passing along the same `prm`.
-/

/-- `R_213` is indexed by `R_212`'s parameters. -/
abbrev R_213.Param := R_212.Param.{u}

/-- **DART `RING_000213`**: `R_212[[X]]`. -/
@[implicit_reducible]
noncomputable def R_213 (prm : R_213.Param.{u}) : Type u := PowerSeries (R_212 prm)

noncomputable instance (prm : R_212.Param.{u}) : CommRing (R_213 prm) :=
  inferInstanceAs (CommRing (PowerSeries (R_212 prm)))

instance (prm : R_212.Param.{u}) : Nontrivial (R_213 prm) :=
  inferInstanceAs (Nontrivial (PowerSeries (R_212 prm)))

attribute [dart_ring] R_213

end DartLean
