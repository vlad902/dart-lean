module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_183.Def

@[expose] public section

namespace DartLean

/-- **`#R_183 = ℵ₀`** (DART `DIM_000003`): countable and of characteristic zero (the canonical map from `M_1(ℚ)` is injective). -/
@[dart_ring_fact]
theorem R_183_card_eq : Cardinal.mk R_183 = Cardinal.aleph0 := by
  have : Countable R_183 := R_183_countable
  exact mk_eq_aleph0_of_ratHom ((R_183.ι 0).comp (algebraMap ℚ (BlockDoubling.Mat 0)))

end DartLean
