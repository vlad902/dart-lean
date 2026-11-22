module

public import DartLean.Slop.Rings.R_147.Def
public import DartLean.Slop.Rings.R_145.Dimension
public import DartLean.Slop.Dimension.RingKrullDimProd
public import DartLean.Slop.ChainConditions.ProdUniform
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

variable {prm : R_147.Param}

/-- **`ringKrullDim R_147 = 1`** (`DIM_000001`): `R_147 = R_145 × R_145`, so the dimension is
`max (dim R_145) (dim R_145) = 1` (`ringKrullDim_prod`, `R_145_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_147_krullDim_eq : ringClassicalKrullDim (R_147 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (R_145 prm × (R_145 prm)) = 1
  rw [ringKrullDim_prod, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_145_krullDim_eq), max_self]

/-- **`udim R_147 = 2`** (`DIM_000006`): `R_147 = R_145 × R_145` with `R_145` uniform
(`R_145_udim_eq`).  The ring is commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_147_udim_eq : udim (R_147 prm) (R_147 prm) = 2 := by
  have hU : IsUniformSubmodule (⊤ : Submodule (R_145 prm) (R_145 prm)) :=
    udim_eq_one_iff'.mp R_145_udim_eq
  exact ProdUniform.udim_prod_eq_two (A := R_145 prm) (B := R_145 prm) hU hU

/-- **`RING_000147` has cardinality `𝔠`** (`DIM_000003`): `R_147 = R_145 × R_145` and
`#R_145 = 𝔠`. -/
@[dart_ring_fact]
theorem R_147_card_eq : Cardinal.mk (R_147 prm) = Cardinal.continuum := by
  change Cardinal.mk (R_145 prm × (R_145 prm)) = _
  rw [Cardinal.mk_prod, Cardinal.lift_id, R_145_card_eq,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

end DartLean
