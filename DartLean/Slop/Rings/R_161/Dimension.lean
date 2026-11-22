module

public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Rings.R_161.RankCompletionCard
public import DartLean.Slop.Rings.R_161.Properties
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

/-! # Dimensions of `R_161`

`DIMENSION_000003` (cardinality): `#(R_161 prm) = #D ^ ℵ₀` for von Neumann's division ring `D`
(`RankCompletion.mk_RC`, using that every block multiplicity `k i ≥ 2`). -/

namespace DartLean

section

open Cardinal

/-- **Cardinality** of Goodearl's simple self-injective regular ring: `#D ^ ℵ₀`. -/
@[dart_ring_fact]
theorem R_161_card_eq (prm : R_161.Param) : #(R_161 prm) = #prm.D ^ ℵ₀ := by
  rw [show #(R_161 prm) = #(RankCompletion.RC prm.k prm.D) from
    mk_congr MulOpposite.opEquiv.symm]
  exact RankCompletion.mk_RC prm.k prm.D prm.hk

end

universe u

/-! ## `RING_000161`: global dimension `≥ 2` on both sides

ZFC lower bound: `R_161` is self-injective on both sides (`P_80_left_R_161`, `P_80_right_R_161`)
and Artinian on neither (`not_P_63_left_R_161`, `not_P_63_right_R_161`); a one-sided hereditary,
self-injective ring is semisimple (`T_272`), so neither side is hereditary.

The exact value is not decided in ZFC: by B. L. Osofsky, *Homological dimension and cardinality*,
Trans. Amer. Math. Soc. 151 (1970) 641–649, Prop. 7 (the ring is regular and right self-injective) and Prop. 5, Theorem A, both global
dimensions are `≥ n + 1` when `2^ℵ₀ = ℵₙ`. -/

/-- **`2 ≤ l.gl.dim R_161`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_161 (prm : R_161.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_161 prm) :=
  two_le_globalDimension_of_P_80_left (P_80_left_R_161 prm) (not_P_63_left_R_161 prm)

/-- **`2 ≤ r.gl.dim R_161`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_161_op (prm : R_161.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_161 prm)ᵐᵒᵖ :=
  two_le_globalDimension_op_of_P_80_right (P_80_right_R_161 prm) (not_P_63_right_R_161 prm)

end DartLean
