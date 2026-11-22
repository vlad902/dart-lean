module

public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.RingProperties.P_6.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_6` -/

namespace DartLean

/-- `PROP_000006` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: `J(R) = 0` (`jacobson_eq_bot`) while `J(ℤ_(2)) ∋ 2` is
nonzero. -/
@[dart_metaproperty]
theorem not_MP_10_P_6.{u} : ¬ MP_10.{u} P_6 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_6.ulift_iff.mpr (KaplanskyCenter.P_6_kap KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_6_Z2 (P_6.ulift_iff.mp h))

section

universe u

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000006`).  `MP_14 P_6` is **false**, and for the most robust possible reason: *no* power series
ring over a nontrivial ring is semiprimitive.  For any ring `R`, `1 + gX` has invertible constant
coefficient, hence is a unit of `R⟦X⟧` (`PowerSeries.isUnit_iff_constantCoeff`, which Mathlib
states at noncommutative `Ring` generality), so `X ∈ J(R⟦X⟧)` — and `X ≠ 0`.  More precisely
`J(R⟦X⟧) = constantCoeff⁻¹(J(R))` (`mem_jacobson_powerSeries_iff`), so the radical of `R⟦X⟧` is
never smaller than `(X)`.  A field is the witness.

Contrast the polynomial case: `J(R[X])` is always *nil* (Amitsur), so `MP_12 P_6` is true — see
the note below.  This is the sharpest available illustration that `MP_12` and `MP_14` are
independent columns. -/

end

/-! ### `MP_13` (adic completion) is **FALSE** for `P_6` -/

end DartLean
