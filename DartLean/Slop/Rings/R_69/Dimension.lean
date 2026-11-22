module

public import DartLean.Slop.Rings.R_69.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

open KrullPoly

@[dart_ring_fact]
theorem R_69_card_eq : Cardinal.mk R_69 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_69

/-- `ringKrullDim R_69 = 1`, DART's recorded classical Krull dimension for `RING_000069`: a
discrete valuation ring is a local PID that is not a field. -/
@[dart_ring_fact]
theorem R_69_krullDim_eq : ringClassicalKrullDim R_69 = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _))

/-! # `DIM_000005` (weak global dimension) for `RING_000069`

`R_69` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

@[dart_ring_fact]
theorem R_69_weakGlobalDim_eq : weakGlobalDim R_69 = 1 := by
  let : IsDomain R_69 := inferInstance
  let : IsPrincipalIdealRing R_69 := inferInstance
  exact weakGlobalDim_eq_one_of_hereditary_of_not_isField R_69
    (fun I ↦ projective_ideal_of_isPrincipalIdealRing I)
    (not_isField_of_ringKrullDim_eq_one ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq))

/-- DART's `DIM_000002` (composition length) for `RING_000069`: `∞`.  `R_69` is a
commutative ring of nonzero Krull dimension (`R_69_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_69_length_eq : Module.length R_69 R_69 = ⊤ := by
  have hnt : Nontrivial R_69 := by unfold R_69; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000069`, **right** value: `∞`.
`R_69` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_69_length_op_eq : Module.length R_69ᵐᵒᵖ R_69ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_69]; exact R_69_length_eq

end DartLean
