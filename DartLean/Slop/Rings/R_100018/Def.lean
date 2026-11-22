module

public import DartLean.Slop.Rings.R_100017.Def

@[expose] public section

/-! # `R_100018`: `B × M₂(B)ᵐᵒᵖ`, `B = 𝔽₂Q`, `Q : 0 → 1, 0 → 2`

The full corner of `R_100017 = M₂(B) × M₂(B)ᵐᵒᵖ` at the idempotent `(E₀₀, 1)`. -/

namespace DartLean

/-- Ring `R_100018`: `B × M₂(B)ᵐᵒᵖ`, the full corner `(E₀₀, 1) R_100017 (E₀₀, 1)`. -/
abbrev R_100018 := R_100017.QB × R_100017.QCᵐᵒᵖ

end DartLean
