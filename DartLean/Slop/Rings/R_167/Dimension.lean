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

/-- **`#R_167 = ℵ₀`** (DART `DIM_000003`): a countably generated polynomial ring over `ℤ` is countable and infinite. -/
@[dart_ring_fact]
theorem R_167_card_eq : Cardinal.mk R_167 = Cardinal.aleph0 := by
  have hle : Cardinal.mk R_167 ≤ Cardinal.aleph0 := by
    have h : Cardinal.mk (MvPolynomial ℕ ℤ) ≤ _ := MvPolynomial.cardinalMk_le_max (σ := ℕ) (R := ℤ)
    refine h.trans ?_
    simp
  have hge : Cardinal.aleph0 ≤ Cardinal.mk R_167 := by
    have : Infinite R_167 :=
      Infinite.of_injective (fun z : ℤ => (MvPolynomial.C z : MvPolynomial ℕ ℤ))
        (MvPolynomial.C_injective _ _)
    exact Cardinal.infinite_iff.mp this
  exact le_antisymm hle hge

/-- DART's `DIM_000001` (Krull dimension) for `RING_000167`: `∞`, from the bound
`ringKrullDim ℤ + #σ ≤ ringKrullDim (MvPolynomial σ ℤ)` for the infinite index type `ℕ`. -/
@[dart_ring_fact]
theorem R_167_krullDim_eq : ringClassicalKrullDim R_167 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  dsimp [R_167]
  have h := ringKrullDim_add_enatCard_le_ringKrullDim_mvPolynomial (R := ℤ) ℕ
  simp only [ENat.card_eq_top_of_infinite, WithBot.coe_top] at h
  exact top_le_iff.mp (le_trans (WithBot.le_add_self Order.bot_lt_krullDim.ne' _) h)

/-- DART `DIM_000004` (left) for `RING_000167`: **`∞`**.  `ℤ[x₀, x₁, …]` localizes to
`K[x₁, …, xₙ]` (`K` a field) for every `n`, which has global dimension `n` (Hilbert's syzygy
theorem), and global dimension does not grow under localization. -/
@[dart_ring_fact]
theorem R_167_globalDimension_eq : globalDimension.{0} R_167 = ⊤ :=
  globalDimension_mvPolynomial_nat_eq_top ℤ

/-- DART `DIM_000005` for `RING_000167`: **`∞`**, by the same localizations. -/
@[dart_ring_fact]
theorem R_167_weakGlobalDim_eq : weakGlobalDim R_167 = ⊤ :=
  weakGlobalDim_mvPolynomial_nat_eq_top ℤ

end DartLean
