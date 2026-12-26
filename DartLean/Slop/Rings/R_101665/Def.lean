module

public import DartLean.Slop.Rings.R_100919.Def

@[expose] public section

/-! # R_101665: `M₂(R_100919)`

This ring has no DaRT `RING` id. It is the `2 × 2` matrix ring over `R_100919 prm`
(`{x ∈ ∏_ℕ D : xₙ ∈ T for almost all n}`, `T` Cohn's simple left PID `R_118.Gen prm` and `D` its
left quotient division ring), indexed by the same parameters `prm : R_118.Param`. -/

namespace DartLean

universe u

/-- `R_101665` is indexed by `R_100919`'s parameters. -/
abbrev R_101665.Param.{v} := R_100919.Param.{v}

/-- **R_101665**: the `2 × 2` matrix ring over `R_100919 prm`. -/
@[implicit_reducible]
def R_101665 (prm : R_101665.Param.{u}) : Type u := Matrix (Fin 2) (Fin 2) (R_100919 prm)

noncomputable instance (prm : R_101665.Param.{u}) : Ring (R_101665 prm) :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) (R_100919 prm)))

instance (prm : R_101665.Param.{u}) : Nontrivial (R_101665 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) (R_100919 prm)))

end DartLean
