module

public import DartLean.Slop.Rings.R_182.Def
public import DartLean.Slop.Dimension.KrullDimZero
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000182`
(`lim ℚ^{2ⁿ}`): **`0`**.  The ring is commutative von Neumann regular
(`R_182_isVonNeumannRegular`), so every prime ideal is maximal.

`R_182` is commutative, so DART's left and right values (both `0`) are the same statement. -/
@[dart_ring_fact]
theorem R_182_krullDim_eq : ringClassicalKrullDim R_182 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_isVonNeumannRegular R_182_isVonNeumannRegular)

/-- **`#R_182 = ℵ₀`** (DART `DIM_000003`): countable and of characteristic zero (the canonical map from `ℚ` is injective). -/
@[dart_ring_fact]
theorem R_182_card_eq : Cardinal.mk R_182 = Cardinal.aleph0 := by
  have : Countable R_182 := R_182_countable
  exact mk_eq_aleph0_of_ratHom ((R_182.ι 0).comp (algebraMap ℚ (R_182.G 0)))

end DartLean
