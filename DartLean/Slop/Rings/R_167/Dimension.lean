module

public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (Krull dimension) for `RING_000167`: `∞`, from the bound
`ringKrullDim ℤ + #σ ≤ ringKrullDim (MvPolynomial σ ℤ)` for the infinite index type `ℕ`. -/
@[dart_ring_fact]
theorem R_167_krullDim_eq : ringClassicalKrullDim R_167 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_167]
  have h := ringKrullDim_add_enatCard_le_ringKrullDim_mvPolynomial (R := ℤ) ℕ
  simp only [ENat.card_eq_top_of_infinite, WithBot.coe_top] at h
  exact top_le_iff.mp (le_trans (WithBot.le_add_self Order.bot_lt_krullDim.ne' _) h)

/-- DART `DIM_000005` for `RING_000167`: **`∞`**, by the same localizations. -/
@[dart_ring_fact]
theorem R_167_weakGlobalDim_eq : weakGlobalDim R_167 = ⊤ :=
  weakGlobalDim_mvPolynomial_nat_eq_top ℤ

end DartLean
