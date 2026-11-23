module

public import DartLean.Slop.Matrix.MatrixFullIdempotent
public import DartLean.Slop.Rings.R_203.Def
public import DartLean.Slop.Rings.R_202.P_149
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Rings.R_203.P_158Reduction
public import DartLean.Slop.RingTheorems.T_470
public import DartLean.Slop.RingTheorems.T_471

@[expose] public section

/-! # `R_203`: ring-property facts

Proofs of `P_m` facts about `R_203` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000158` (IC ring) as **false** for `RING_000203` (`= M₃(R_202)`), while it
is true for the commutative base `R_202` — Khurana–Lam's example that internal cancellation is not
a Morita invariant.

The reason is the hairy ball theorem: `R_202 = ℝ[x, y, z]/(x² + y² + z² − 1)` is the coordinate
ring of `S²`, and its module of tangent fields `P = ker(R³ →  R, (a, b, c) ↦ ax + by + cz)`
satisfies `P ⊕ R ≅ R³ ≅ R² ⊕ R` with `P ≇ R²`.  Reading `M₃(R_202)` as `End(R_202³)`, that is
precisely a failure of internal cancellation.  The algebraic reduction (a free `P` yields a
nowhere-zero polynomial tangent field on `S²`) is `not_P_158_R_203_of_hairyBall`
(`P_158Reduction.lean`); the hairy ball theorem itself is `R_203.statement` (Milnor's
analytic proof, `HairyBall.lean`). -/
@[dart_ring_property]
theorem not_P_158_R_203 : ¬ P_158 R_203 :=
  not_P_158_R_203_of_hairyBall R_203.statement

end

section

/-- **`RING_000203` (`M₃(R_202)`) is compressible** (`PROP_000144`): `R_202` is a commutative
Noetherian domain, so every nonzero idempotent of `M₃(R_202)` is full
(`MatrixFullIdempotent.p144`). -/
@[dart_ring_property]
theorem P_144_R_203 : P_144 R_203 := MatrixFullIdempotent.p144 (S := R_202) (n := Fin 3)

end

end DartLean
