module

public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_7_card_eq : Cardinal.mk R_7 = ℵ₀ := by
  dsimp [R_7]
  rw [Polynomial.cardinalMk_eq_max, max_eq_right Cardinal.mk_le_aleph0]

@[dart_ring_fact]
theorem R_7_krullDim_eq : ringClassicalKrullDim R_7 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_7]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField ℚ)

/-! # `DIM_000005` (weak global dimension) for `RING_000007`

`R_7` is a principal ideal domain that is not a field, so every ideal is projective
(`projective_ideal_of_isPrincipalIdealRing`) and it is not semisimple; hence its weak global
dimension is `1`.
-/

@[dart_ring_fact]
theorem R_7_weakGlobalDim_eq : weakGlobalDim R_7 = 1 := by
  let : IsDomain R_7 := inferInstanceAs (IsDomain (Polynomial ℚ))
  let : IsPrincipalIdealRing R_7 := inferInstanceAs (IsPrincipalIdealRing (Polynomial ℚ))
  exact weakGlobalDim_eq_one_of_hereditary_of_not_isField R_7
    (fun I ↦ projective_ideal_of_isPrincipalIdealRing I)
    (not_isField_of_ringKrullDim_eq_one ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_7_krullDim_eq))

/-- DART's `DIM_000002` (composition length) for `RING_000007`: `∞`.  `R_7` is a
commutative ring of nonzero Krull dimension (`R_7_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_7_length_eq : Module.length R_7 R_7 = ⊤ := by
  have hnt : Nontrivial R_7 := by unfold R_7; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_7_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000007`, **right** value: `∞`.
`R_7` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_7_length_op_eq : Module.length R_7ᵐᵒᵖ R_7ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_7]; exact R_7_length_eq

end DartLean
