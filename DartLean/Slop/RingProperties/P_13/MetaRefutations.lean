module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_13` -/

namespace DartLean

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000013`).  `MP_14 P_13` is **false**: unit regularity implies von Neumann regularity, and *no*
power series ring over a nontrivial ring is von Neumann regular.  Directly: `X = X * u * X` reads
`X = X * (u * X)` with `u * X` of vanishing constant coefficient, so comparing the coefficient of
`X¹` gives `1 = 0` (`X_pow_ne_X_pow_mul`, `DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`).  A field is
the witness, and unitality of the middle factor is never used — the refutation is really of the
weaker `P_14`.

DART already records `MP_12 P_13` false. -/

/-- A field is unit regular (`x⁻¹` is a unit witness, `1` for `x = 0`). -/
theorem QWitness.p13 : P_13.left QWitness.{u} := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp⟩
  · exact ⟨Units.mk0 x⁻¹ (inv_ne_zero hx), by
      simp only [Units.val_mk0]
      rw [mul_inv_cancel₀ hx, one_mul]⟩

end DartLean
