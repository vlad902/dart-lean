module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_202.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-- The constants inject into `R_202`: evaluation at `(0, 0, 1)` retracts them. -/
theorem π_202_C_injective : Function.Injective (fun r : ℝ ↦ π_202 (C r)) := by
  intro a b hab
  have hev := congrArg ev001_202 hab
  simpa using hev

/-- `ℝ[x, y, z]/(x² + y² + z² − 1)` contains a copy of `ℝ` (the constants inject, as evaluation
at `(0, 0, 1)` retracts them), so it is uncountable. -/
@[dart_ring_property]
theorem not_P_149_R_202 : ¬ P_149 R_202 := by
  dsimp [P_149]
  intro h
  exact Uncountable.not_countable (α := ℝ) π_202_C_injective.countable

end DartLean
