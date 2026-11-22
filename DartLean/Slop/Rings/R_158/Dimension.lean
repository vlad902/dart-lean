module

public import DartLean.Slop.Rings.R_158.Properties
public import DartLean.Slop.Rings.R_158.AnnPair
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_158 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_158`) and of characteristic zero (it receives a ring map from `ℚ`). -/
@[dart_ring_fact]
theorem R_158_card_eq : Cardinal.mk R_158 = Cardinal.aleph0 := by
  have : Countable R_158 := P_149_R_158
  exact mk_eq_aleph0_of_ratHom (algebraMap ℚ (MvPolynomial ℤ ℚ ⧸ R_158Ideal))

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

/-- **`globalDimension R_158 = ⊤`** (`DIM_000004`), from `R_158_weakGlobalDim_eq`. -/
@[dart_ring_fact]
theorem R_158_globalDimension_eq : globalDimension.{0} R_158 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_158_weakGlobalDim_eq

end DartLean
