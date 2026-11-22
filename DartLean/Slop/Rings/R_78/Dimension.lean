module

public import DartLean.Slop.Rings.R_78.Def
public import DartLean.Slop.Rings.R_78.Properties
public import DartLean.Slop.Rings.R_39.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_57.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

variable {prm : R_78.Param}

/-- DART's `DIM_000002` (composition length) for `RING_000078`: `∞`.  `R_78` is not semilocal (`not_P_24_R_78`), and an Artinian ring is semilocal. -/
@[dart_ring_fact]
theorem R_78_length_eq (prm : R_78.Param) : Module.length (R_78 prm) (R_78 prm) = ⊤ :=
  length_self_eq_top_of_not_P_24 (not_P_24_R_78 prm)

/-- DART's `DIM_000002` (composition length) for `RING_000078`, **right** value: `∞`.
`P_24` (semilocal) is symmetric, so the same refutation covers `R_78ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_78_length_op_eq (prm : R_78.Param) : Module.length (R_78 prm)ᵐᵒᵖ (R_78 prm)ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_not_P_24 (not_P_24_R_78 prm)

/-- **`RING_000078` has cardinality `𝔠`** (`DIM_000003`): `R_78ᵐᵒᵖ ≅ R_39`
(`R_39.equivR78Op`) and `#R_39 = 𝔠`. -/
@[dart_ring_fact]
theorem R_78_card_eq (prm : R_78.Param) : Cardinal.mk (R_78 prm) = Cardinal.continuum := by
  rw [← (R_39_card_eq prm), R_39.equivR78Op.toEquiv.cardinal_eq,
    MulOpposite.opEquiv.cardinal_eq]

/-- **DART's `DIM_000001` for `RING_000078`: `0`.**  Page's `[[Q, S], [0, D]]` has the classical
Krull dimension of its diagonal `Q × D`, with `Q = R_57` von Neumann regular commutative and
`D = Q/M` a field. -/
@[dart_ring_fact]
theorem R_78_krullDim_eq (prm : R_78.Param) : ringClassicalKrullDim (R_78 prm) = 0 := by
  change ringClassicalKrullDim (Triangular Q_78 (D_78 prm) (R_78N prm)) = 0
  have hQ : ringKrullDim Q_78 = 0 := ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_57_krullDim_eq)
  have hD : ringKrullDim (D_78 prm) = 0 := ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (I_39 prm)).mp I_39_isMaximal)
  have : Nontrivial (D_78 prm) :=
    Ideal.Quotient.nontrivial_iff.mpr I_39_isMaximal.ne_top
  rw [ringClassicalKrullDim_triangular_comm, hQ, hD, max_self]

end DartLean
