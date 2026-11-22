module

public import DartLean.Slop.Rings.R_27.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_27_card_eq : Cardinal.mk R_27 = 𝔠 := by
  dsimp [R_27]
  have e : PowerSeries ℝ ≃ (ℕ → ℝ) :=
    Equiv.arrowCongr (Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)) (Equiv.refl ℝ)
  rw [Cardinal.mk_congr e, ← Cardinal.power_def, Cardinal.mk_real, Cardinal.mk_nat,
    Cardinal.continuum_power_aleph0]

/-! # `DIM_000005` (weak global dimension) for `RING_000027`

`R_27` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

end DartLean
