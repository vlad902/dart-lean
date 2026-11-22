module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_152.Def
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Basic.Real.Star

@[expose] public section

open scoped Matrix

namespace DartLean

/-- `RING_000152` (`M_2(ℝ) × M_2(ℝ)`) is **involutive** (`PROP_000163`): componentwise
transpose (conjugate transpose over `ℝ`, with trivial star on `ℝ`). -/
@[dart_ring_property]
theorem P_163_R_152 : P_163 R_152 :=
  ⟨inferInstanceAs (StarRing (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ))⟩

end DartLean
