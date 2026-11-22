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

@[dart_ring_fact]
theorem R_27_krullDim_eq : ringClassicalKrullDim R_27 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_27]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one (PowerSeries ℝ)
    (IsDiscreteValuationRing.not_isField (PowerSeries ℝ))

/-! # `DIM_000005` (weak global dimension) for `RING_000027`

`R_27` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

@[dart_ring_fact]
theorem R_27_weakGlobalDim_eq : weakGlobalDim R_27 = 1 := by
  let : IsDomain R_27 := inferInstanceAs (IsDomain (PowerSeries ℝ))
  let : IsPrincipalIdealRing R_27 := inferInstanceAs (IsPrincipalIdealRing (PowerSeries ℝ))
  exact weakGlobalDim_eq_one_of_hereditary_of_not_isField R_27
    (fun I ↦ projective_ideal_of_isPrincipalIdealRing I)
    (not_isField_of_ringKrullDim_eq_one ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_27_krullDim_eq))

/-- DART's `DIM_000002` (composition length) for `RING_000027`: `∞`.  `R_27` is a
commutative ring of nonzero Krull dimension (`R_27_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_27_length_eq : Module.length R_27 R_27 = ⊤ := by
  have hnt : Nontrivial R_27 := by unfold R_27; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_27_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000027`, **right** value: `∞`.
`R_27` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_27_length_op_eq : Module.length R_27ᵐᵒᵖ R_27ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_27]; exact R_27_length_eq

end DartLean
