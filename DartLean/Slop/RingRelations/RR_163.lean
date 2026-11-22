module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_184.Def
public import DartLean.Slop.Rings.R_27.Def
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000163`: `RING_000184` (`ℚ[[X]]`) `SUBRING_OF` `RING_000027` (`ℝ[[x]]`).
Coefficientwise along the (injective) field embedding `ℚ ↪ ℝ`. -/
@[dart_ring_rel]
theorem RR_163 : SubringOf R_184 R_27 :=
  ⟨PowerSeries.map (algebraMap ℚ ℝ), PowerSeries.map_injective _ (algebraMap ℚ ℝ).injective⟩

end DartLean
