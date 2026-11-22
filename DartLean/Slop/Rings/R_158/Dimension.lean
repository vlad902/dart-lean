module

public import DartLean.Slop.Rings.R_158.AnnPair
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace DartLean

/-- **`ringKrullDim R_158 = ⊤`** (`DIM_000001`): every countable commutative `ℚ`-algebra is a
quotient of `R_158` (`R_158.exists_surjective`: send the variables `x_{3^k}`, indexed by the
progression-free set of powers of `3`, anywhere and the rest to `0`); in particular so is the
polynomial ring `ℚ[x₀, x₁, …]`, of infinite Krull dimension. -/
@[dart_ring_fact]
theorem R_158_krullDim_eq : ringClassicalKrullDim R_158 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨f, hf⟩ := R_158.exists_surjective (MvPolynomial ℕ ℚ)
  refine top_le_iff.mp ?_
  rw [← ringKrullDim_mvPolynomial_of_infinite (R := ℚ) (σ := ℕ)]
  exact ringKrullDim_le_of_surjective f hf

/-- **`weakGlobalDim R_158 = ⊤`** (`DIM_000005`).  Inverting the variables `xⱼ` for a suitable
progression-free `J ∋ 2` (with `J ∪ {0}`, `J ∪ {1}` progression-free and every other index killed
by a progression through two elements of `J`) leaves the localization with the Osofsky annihilator
pair `ann x₀ = (x₁)`, `ann x₁ = (x₀)` (`R_158.AP.weakGlobalDim_L`); weak global dimension does not
increase under localization. -/
@[dart_ring_fact]
theorem R_158_weakGlobalDim_eq : weakGlobalDim R_158 = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_localization R_158.AP.M R_158.AP.weakGlobalDim_L

end DartLean
