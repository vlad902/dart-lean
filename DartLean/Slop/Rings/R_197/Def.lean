module

public import DartLean.Slop.Rings.R_196.Def

@[expose] public section

/-! # DART `RING_000197`: `M₂(R_196)`

DaRT: *`R = M₂(S)` where `S = R_196`.* The parameter is `R_196`'s (a skew field `D ⊇ V ⊔ V`), so
`R_197` is a function of `R_196.Param`. -/

namespace DartLean

universe u

/-- `R_197` is indexed by `R_196`'s parameters. -/
abbrev R_197.Param := R_196.Param.{u}

/-- **`RING_000197`**: the `2 × 2` matrix ring over `R_196 prm`. -/
@[implicit_reducible]
def R_197 (prm : R_197.Param.{u}) : Type u := Matrix (Fin 2) (Fin 2) (R_196 prm)

noncomputable instance (prm : R_196.Param.{u}) : Ring (R_197 prm) :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) (R_196 prm)))

instance (prm : R_196.Param.{u}) : Nontrivial (R_197 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) (R_196 prm)))

attribute [dart_ring] R_197

end DartLean
