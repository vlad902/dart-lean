module

public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Rings.R_19.Uniform
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Tactic.ENatToNat

@[expose] public section

namespace DartLean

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
