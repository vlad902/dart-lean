module

public import DartLean.Rings.R_6.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Rings.R_6.Dimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000002` (composition length) for `RING_000006`: `∞`.  `R_6` is a
commutative ring of nonzero Krull dimension (`R_6_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_6_length_eq : Module.length R_6 R_6 = ⊤ := by
  have hnt : Nontrivial R_6 := by unfold R_6; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_6_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000006`, **right** value: `∞`.
`R_6` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_6_length_op_eq : Module.length R_6ᵐᵒᵖ R_6ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_6]; exact R_6_length_eq

end DartLean
