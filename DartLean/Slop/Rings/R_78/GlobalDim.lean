module

public import DartLean.Slop.Rings.R_39.GlobalDim
public import DartLean.Slop.Rings.R_78.Properties

@[expose] public section

/-! # `DIM_000004` (right) for `RING_000078`: `r.gl.dim = alephIndex 𝔠 + 1`

Transposition gives `R_78ᵐᵒᵖ ≅ R_39` (`R_39.equivR78Op`), so the right global dimension of Page's
ring is the left global dimension of Chase's ring, `alephIndex 𝔠 + 1` (`R_39_globalDimension_eq`),
for every parameter. -/

namespace DartLean

/-- **`DIM_000004` (right) for `RING_000078`: `r.gl.dim R_78 = alephIndex 𝔠 + 1`**, for every
parameter. -/
@[dart_ring_fact]
theorem R_78_globalDimension_op_eq (prm : R_78.Param) :
    globalDimension.{0} (R_78 prm)ᵐᵒᵖ =
      ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) :=
  (globalDimension_eq_of_ringEquiv (R_39.equivR78Op (prm := prm)).symm).trans
    (R_39_globalDimension_eq prm)

end DartLean
