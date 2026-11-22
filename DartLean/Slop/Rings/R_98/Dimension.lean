module

public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.RingTheorems.T_100462
public import DartLean.Slop.Rings.R_98.P_generated

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `ℵ₀` for `RING_000098`.**  `ℚ[x_1, …, x_n]` is countable
(`ℚ` is, `Fin n` finite) and infinite (the constants `ℚ` embed via `C`). -/
@[dart_ring_fact]
theorem R_98_card_eq (prm : R_98.Param) : Cardinal.mk (R_98 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_98 prm) := by
    change Countable (MvPolynomial (Fin prm.n) ℚ)
    exact Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  have hi : Infinite (R_98 prm) := by
    change Infinite (MvPolynomial (Fin prm.n) ℚ)
    exact Infinite.of_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
  exact Cardinal.mk_eq_aleph0 _

/-- **DART `DIM_000001` for `RING_000098` is `n`**: `ℚ` is Noetherian (a field), so
`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` gives `dim ℚ[x_1,…,x_n] = dim ℚ + n = n`
(`ringKrullDim_eq_zero_of_field`). -/
@[dart_ring_fact]
theorem R_98_krullDim_eq (prm : R_98.Param) : ringClassicalKrullDim (R_98 prm) = (prm.n : ℕ∞) := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  unfold R_98
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := ℚ) (ι := Fin prm.n),
    ringKrullDim_eq_zero_of_field ℚ, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_cast

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_98_krullDim_op_eq (prm : R_98.Param) :
    ringClassicalKrullDim (R_98 prm)ᵐᵒᵖ = (prm.n : ℕ∞) := by
  rw [ringClassicalKrullDim_op]; exact R_98_krullDim_eq prm

/-- The global dimension of `R_98`: its Krull dimension, `R_98` being regular (`T_100053`). -/
@[dart_ring_fact]
theorem R_98_globalDimension_eq (prm : R_98.Param) :
    globalDimension.{0} (R_98 prm) = (prm.n : ℕ∞) :=
  (T_100053 (P_116_R_98 prm)).1.trans (R_98_krullDim_eq prm)

/-- The right global dimension of the commutative ring `R_98` is the left one. -/
@[dart_ring_fact]
theorem R_98_globalDimension_op_eq (prm : R_98.Param) :
    globalDimension.{0} (R_98 prm)ᵐᵒᵖ = (prm.n : ℕ∞) :=
  (globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite (R_98 prm))).symm.trans
    (R_98_globalDimension_eq prm)

/-- The weak global dimension of the Noetherian ring `R_98` is its global dimension (`T_100462`). -/
@[dart_ring_fact]
theorem R_98_weakGlobalDim_eq (prm : R_98.Param) : weakGlobalDim (R_98 prm) = (prm.n : ℕ∞) :=
  (T_100462 (P_64_left_R_98 prm)).trans (R_98_globalDimension_eq prm)

end DartLean
