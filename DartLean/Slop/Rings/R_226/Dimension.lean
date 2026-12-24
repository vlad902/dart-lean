module

public import DartLean.Slop.Rings.R_155.Dimension
public import DartLean.Slop.Rings.R_226.Properties

@[expose] public section

/-! # The cardinality of the ring of real-analytic germs -/

namespace DartLean

/-- Analytic germs embed in the smooth germs, and the constants embed `ℝ`. -/
@[dart_ring_fact]
theorem R_226_card_eq : Cardinal.mk R_226 = Cardinal.continuum :=
  le_antisymm (R_155_card_eq ▸ Cardinal.mk_le_of_injective R_226.toSmooth_injective)
    (Cardinal.mk_real ▸ Cardinal.mk_le_of_surjective R_226.eval_surjective)

end DartLean
