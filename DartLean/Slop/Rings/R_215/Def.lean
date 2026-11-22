module

public import DartLean.Slop.Rings.R_214.Def
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000215`: a polynomial ring that is not ACCP

DaRT: *`R = R_{214}[X]`.*

`R_214` (`Slop/Rings/R_214/Def.lean`) is DaRT's ACCP ring `K[X_1, X_2, …]/(X_n(X_{n-1}-X_n))`
localized at `(x_1, x_2, …)`; `R_215` is the polynomial ring over it in one indeterminate.  It
introduces no new datum: it reuses `R_214`'s own `R_214.Param`, passing along the same `prm`. -/

/-- `R_215` is indexed by `R_214`'s parameters. -/
abbrev R_215.Param := R_214.Param.{u}

/-- **DART `RING_000215`**: `R_214[X]`. -/
@[implicit_reducible]
noncomputable def R_215 (prm : R_215.Param.{u}) : Type u := Polynomial (R_214 prm)

noncomputable instance (prm : R_214.Param.{u}) : CommRing (R_215 prm) :=
  inferInstanceAs (CommRing (Polynomial (R_214 prm)))

instance (prm : R_214.Param.{u}) : Nontrivial (R_215 prm) :=
  inferInstanceAs (Nontrivial (Polynomial (R_214 prm)))

attribute [dart_ring] R_215

end DartLean
