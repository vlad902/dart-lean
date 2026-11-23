module

public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Slop.RingTheorems.T_100053
public import DartLean.Slop.RingTheorems.T_100462
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.RingTheorems.T_283
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_308
public import DartLean.Slop.RingTheorems.T_328
public import DartLean.Slop.RingTheorems.T_352
public import DartLean.Slop.RingTheorems.T_394
public import DartLean.Slop.Rings.R_98.P_114
public import DartLean.Slop.Rings.R_98.P_116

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

/-- The global dimension of `R_98` is `n`: `R_98` is regular (`T_100053`), so it equals the
(classical) Krull dimension, and `ℚ` is Noetherian (a field), so
`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` gives `dim ℚ[x_1,…,x_n] = dim ℚ + n = n`
(`ringKrullDim_eq_zero_of_field`). -/
@[dart_ring_fact]
theorem R_98_globalDimension_eq (prm : R_98.Param) :
    globalDimension.{0} (R_98 prm) = (prm.n : ℕ∞) :=
  (T_100053 (P_116_R_98 prm)).1.trans (by
    rw [ringClassicalKrullDim_eq_ringKrullDim]
    unfold R_98
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := ℚ) (ι := Fin prm.n),
      ringKrullDim_eq_zero_of_field ℚ, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_cast)

end DartLean
