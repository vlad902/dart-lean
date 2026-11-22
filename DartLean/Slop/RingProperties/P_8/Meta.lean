module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

@[dart_metaproperty]
theorem MP_3_P_8 : MP_3 P_8 := by
  dsimp [MP_3, P_8]
  intro R _ S h
  infer_instance

@[dart_metaproperty]
theorem MP_10_P_8 : MP_10 P_8 := MP_10_of_MP_3 MP_3_P_8

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000008`).

`P_8` *is* `IsDomain`, and a domain has no idempotents besides `0` and `1` (`x * (x - 1) = 0` and no zero
divisors).  A *full* idempotent cannot be `0` (that would force `1 ∈ ⊥`), so `e = 1` and the corner
`eRe` is `R` itself.  See `DartLean.MP_8_of_isDomain`.

Note the fullness hypothesis is genuinely doing work here: without it `e = 0` is legal and `0R0` is
the zero ring, which is not a domain — so the corresponding `MP_7` statement is **false** for this
property. -/
@[dart_metaproperty]
theorem MP_8_P_8 : MP_8 P_8 := MP_8_of_isDomain P_8 fun h ↦ h

theorem P_8_qWitness : P_8 QWitness.{u} := by dsimp [P_8]; infer_instance

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000008`).

Classical and free.  `MP_9`'s standing `Nontrivial (Localization S)` forces `0 ∉ S`
(`zero_notMem_of_nontrivial_localization`), and in a domain every nonzero element is a
nonzerodivisor, so `S ≤ R⁰` (`le_nonZeroDivisors_of_nontrivial_localization`) and
`IsLocalization.isDomain_of_le_nonZeroDivisors` applies.  The `Nontrivial` guard is load-bearing:
`0 ∈ S` would make `Localization S` the zero ring, which is not a domain.
Atiyah–Macdonald, *Introduction to Commutative Algebra*, Ch. 3. -/
@[dart_metaproperty]
theorem MP_9_P_8 : MP_9 P_8 := by
  dsimp [MP_9, P_8, RingProperty.left]
  intro R _ S _ h
  have := h
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (le_nonZeroDivisors_of_nontrivial_localization S)

/-! ### Polynomial rings (`MP_12`) and power series rings (`MP_14`) — both **TRUE**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000008`).

Both are the classical degree/order arguments and both are already Mathlib instances at
*noncommutative* `Ring` generality, which is exactly what `MP_12`/`MP_14` quantify over: the top
coefficient of a product of nonzero polynomials over a domain is the product of the top
coefficients (`Polynomial.instIsDomain`, gated on `IsCancelAdd`, automatic for a ring), and the
order of a product of power series is the sum of the orders
(`PowerSeries.instIsDomain`, via `PowerSeries.order_mul`).  Lam, *A First Course in
Noncommutative Rings*, 2nd ed., §1. -/

/-- **Polynomial rings.**  `R[X]` is a domain whenever `R` is. -/
@[dart_metaproperty]
theorem MP_12_P_8 : MP_12 P_8 := by
  dsimp [MP_12, P_8, RingProperty.left]
  intro R _ h
  have := h
  infer_instance

/-- **Power series rings.**  `R⟦X⟧` is a domain whenever `R` is. -/
@[dart_metaproperty]
theorem MP_14_P_8 : MP_14 P_8 := by
  dsimp [MP_14, P_8, RingProperty.left]
  intro R _ h
  have := h
  infer_instance

end DartLean
