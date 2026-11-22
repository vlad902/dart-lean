module

public import DartLean.Slop.Rings.R_162.Properties
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000162`: global dimension `≥ 2` on both sides

ZFC lower bound: `R_162` is self-injective on both sides (`P_80_left_R_162`, `P_80_right_R_162`)
and Artinian on neither (`not_P_63_left_R_162`, `not_P_63_right_R_162`); a one-sided hereditary,
self-injective ring is semisimple (`T_272`), so neither side is hereditary.

The exact value is not decided in ZFC: by B. L. Osofsky, *Homological dimension and cardinality*,
Trans. Amer. Math. Soc. 151 (1970) 641–649, Prop. 7 (the ring is regular and right self-injective) and Prop. 5, Theorem A, both global
dimensions are `≥ n + 1` when `2^ℵ₀ = ℵₙ`. -/

/-- **`2 ≤ l.gl.dim R_162`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_162 (prm : R_162.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_162 prm) :=
  two_le_globalDimension_of_P_80_left (P_80_left_R_162 prm) (not_P_63_left_R_162 prm)

/-- **`2 ≤ r.gl.dim R_162`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_162_op (prm : R_162.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_162 prm)ᵐᵒᵖ :=
  two_le_globalDimension_op_of_P_80_right (P_80_right_R_162 prm) (not_P_63_right_R_162 prm)

end DartLean
