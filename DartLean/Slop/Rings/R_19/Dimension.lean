module

public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Slop.Triangular.TriangularCornerReflect
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_19.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Radicals.SemilocalRefutations

@[expose] public section

namespace DartLean

/-- DART's `cardinality = ℵ₀` for `RING_000019`. -/
@[dart_ring_fact]
theorem R_19_card_eq : Cardinal.mk R_19 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000002` (composition length) for `RING_000019`: `∞`.  The `(1,1)`-entry
is a surjection onto `ℤ` (`Triangular.not_P_63_of_corner`), and `ℤ` is not Artinian. -/
@[dart_ring_fact]
theorem R_19_length_eq : Module.length R_19 R_19 = ⊤ :=
  length_self_eq_top
    (Triangular.not_P_63_of_corner (A := ℤ) (B := ℚ) (N := R_19N) DartLean.SemilocalRefute.not_isArtinianRing_int)

/-- DART's `DIM_000002` (composition length) for `RING_000019`, **right** value: `∞`.
`length_triangular_op` gives `ℓ(R_19ᵐᵒᵖ) = ℓ_{ℚᵐᵒᵖ}(N) + (ℓ(ℤᵐᵒᵖ) + ℓ(ℚᵐᵒᵖ))`, and the
`(1,1)`-summand `ℓ(ℤᵐᵒᵖ) = ℓ(ℤ)` is already `∞`. -/
@[dart_ring_fact]
theorem R_19_length_op_eq : Module.length R_19ᵐᵒᵖ R_19ᵐᵒᵖ = ⊤ := by
  change Module.length (Triangular ℤ ℚ R_19N)ᵐᵒᵖ (Triangular ℤ ℚ R_19N)ᵐᵒᵖ = ⊤
  rw [length_triangular_op ℤ ℚ R_19N, length_op_eq_length ℤ, length_int_eq_top]
  simp

/-- **DART's `DIM_000006` for `RING_000019`**, left: uniform dimension `2` (`_RR` is the sum of the
two uniform left ideals `colOne`, `colTwo`, `R_19_isUniformSum_two`). -/
@[dart_ring_fact]
theorem R_19_udim_eq : udim R_19 R_19 = 2 :=
  udim_eq_of_isUniformSum R_19_isUniformSum_two isEssential_top

/-- **DART's `DIM_000001` for `RING_000019`: `1`.**  `[[ℤ, ℚ], [0, ℚ]]` has the classical Krull
dimension of its diagonal `ℤ × ℚ` (the off-diagonal ideal is square-zero), i.e. `max 1 0`. -/
@[dart_ring_fact]
theorem R_19_krullDim_eq : ringClassicalKrullDim R_19 = 1 := by
  change ringClassicalKrullDim (Triangular ℤ ℚ R_19N) = 1
  rw [ringClassicalKrullDim_triangular_comm, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ
    Int.not_isField, ringKrullDim_eq_zero_of_field]
  norm_num

/-- **`DIM_000004` (left) for `RING_000019`: global dimension `2`.**  `R_19` is countable and
left semihereditary, so every left ideal is the union of a countable chain of finitely generated,
hence projective, left ideals and has `pd ≤ 1` (Auslander); and `R_19` is not left hereditary
(`not_P_70_left_R_19`). -/
@[dart_ring_fact]
theorem R_19_globalDimension_eq : globalDimension.{0} R_19 = 2 := by
  have : Countable R_19 := P_149_R_19
  exact DartLean.globalDimension_eq_two_of_countable_of_P_71_left P_71_left_R_19 not_P_70_left_R_19

section
/-- **DART's `DIM_000006` for `RING_000019`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_19_udim_op_eq : udim R_19ᵐᵒᵖ R_19ᵐᵒᵖ = 2 :=
  UDC.Tri.udim_op_eq_two (A := ℤ) (B := ℚ) (N := R_19N) (UDC.isUniform_top_of_divisionRing _)
    (UDC.isUniform_top_op_self ℚ) fun a ha => ⟨R_19N.of 1, by
      change ((a • (1 : ℚ)) : ℚ) ≠ 0
      simpa using ha⟩
end

end DartLean
