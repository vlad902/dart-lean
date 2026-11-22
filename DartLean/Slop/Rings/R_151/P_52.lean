module

public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Rings.R_151.Coordinates

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # `𝔸_ℚ` is clean

DART's reason for `PROP_000052` (`has_on_left = true`) is *"elementary, using properties of adeles
and the local coordinate rings"*.  Concretely, `a = e + u` is produced **coordinatewise**, and the
only thing that needs care is that the unit `u` has an inverse which is again an adele.

* At an infinite place `ℚ_v` is a field: put `e_v = 1` when `a_v = 0` (so `u_v = -1`) and `e_v = 0`
  otherwise (so `u_v = a_v ≠ 0`).
* At a finite place put `e_v = 1` exactly when `|a_v|_v < 1`.  Then `|u_v|_v ≥ 1` in **all** cases:
  if `|a_v| < 1` then `u_v = a_v - 1` has `|u_v| = 1` by the ultrametric inequality, and otherwise
  `u_v = a_v` already has `|a_v| ≥ 1`.  Hence `u_v ≠ 0` and `|u_v^{-1}| ≤ 1`, so `u⁻¹` is
  integral at *every* place and is a finite adele.  (`e` is integral everywhere too, its
  coordinates being `0` or `1`.) -/

namespace R_151

/-! ### The infinite factor -/

open scoped Classical in
/-- The idempotent part at the infinite places. -/
noncomputable def infClean (x : InfiniteAdeleRing ℚ) : InfiniteAdeleRing ℚ :=
  fun v => if x v = 0 then 1 else 0

theorem infClean_isIdempotentElem (x : InfiniteAdeleRing ℚ) :
    IsIdempotentElem (infClean x) := by
  classical
  funext v
  change (if x v = 0 then (1 : v.Completion) else 0) * (if x v = 0 then 1 else 0) =
    if x v = 0 then 1 else 0
  by_cases h : x v = 0 <;> simp [h]

theorem infClean_sub_ne_zero (x : InfiniteAdeleRing ℚ) (v : InfinitePlace ℚ) :
    (x - infClean x) v ≠ 0 := by
  classical
  change x v - (if x v = 0 then (1 : v.Completion) else 0) ≠ 0
  by_cases h : x v = 0
  · rw [ite_eq_left h, h, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [ite_eq_right h, sub_zero]
    exact h

theorem infClean_isUnit (x : InfiniteAdeleRing ℚ) : IsUnit (x - infClean x) := by
  refine isUnit_iff_exists_inv.mpr ⟨fun v => ((x - infClean x) v)⁻¹, ?_⟩
  funext v
  change (x - infClean x) v * ((x - infClean x) v)⁻¹ = (1 : InfiniteAdeleRing ℚ) v
  rw [mul_inv_cancel₀ (infClean_sub_ne_zero x v)]
  rfl

/-! ### The finite factor -/

/-- The `v`-th coordinate of the idempotent part at the finite places. -/
noncomputable def finCleanFun (x : FiniteAdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ) :
    v.adicCompletion ℚ := if Valued.v (x v) < 1 then 1 else 0

theorem finCleanFun_mem (x : FiniteAdeleRing ℤ ℚ) :
    ∀ᶠ v in Filter.cofinite, finCleanFun x v ∈ v.adicCompletionIntegers ℚ :=
  Filter.Eventually.of_forall fun v => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, finCleanFun]
    by_cases h : Valued.v (x v) < 1 <;> simp [h]

/-- The idempotent part at the finite places: `1` exactly where `a` is in the maximal ideal. -/
noncomputable def finClean (x : FiniteAdeleRing ℤ ℚ) : FiniteAdeleRing ℤ ℚ :=
  ⟨finCleanFun x, finCleanFun_mem x⟩

theorem finClean_apply (x : FiniteAdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ) :
    finClean x v = if Valued.v (x v) < 1 then 1 else 0 := rfl

theorem finClean_isIdempotentElem (x : FiniteAdeleRing ℤ ℚ) :
    IsIdempotentElem (finClean x) := by
  refine DFunLike.coe_injective (funext fun v => ?_)
  change finClean x v * finClean x v = finClean x v
  rw [finClean_apply]
  by_cases h : Valued.v (x v) < 1 <;> simp [h]

theorem one_le_finClean_sub (x : FiniteAdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ) :
    1 ≤ Valued.v ((x - finClean x) v) := by
  have hcoord : (x - finClean x) v = x v - finClean x v := rfl
  rw [hcoord, finClean_apply]
  by_cases h : Valued.v (x v) < 1
  · rw [ite_eq_left h, show x v - 1 = -1 + x v by ring,
      Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg, map_one]),
      Valuation.map_neg, map_one]
  · rw [ite_eq_right h, sub_zero]
    exact not_lt.mp h

theorem finClean_sub_ne_zero (x : FiniteAdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ) :
    (x - finClean x) v ≠ 0 := by
  intro hc
  have hh := one_le_finClean_sub x v
  rw [hc, map_zero] at hh
  exact absurd hh (by simp)

theorem finCleanInv_mem (x : FiniteAdeleRing ℤ ℚ) :
    ∀ᶠ v in Filter.cofinite,
      ((x - finClean x) v)⁻¹ ∈ v.adicCompletionIntegers ℚ :=
  Filter.Eventually.of_forall fun v => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀]
    exact inv_le_one_of_one_le₀ (one_le_finClean_sub x v)

theorem finClean_isUnit (x : FiniteAdeleRing ℤ ℚ) : IsUnit (x - finClean x) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨⟨fun v => ((x - finClean x) v)⁻¹, finCleanInv_mem x⟩, ?_⟩
  refine DFunLike.coe_injective (funext fun v => ?_)
  change (x - finClean x) v * ((x - finClean x) v)⁻¹ = (1 : FiniteAdeleRing ℤ ℚ) v
  rw [mul_inv_cancel₀ (finClean_sub_ne_zero x v)]
  rfl

theorem P_52_AB : P_52 AB := by
  intro a
  refine ⟨(infClean a.1, finClean a.2), a - (infClean a.1, finClean a.2), ?_, ?_, by ring⟩
  · exact Prod.ext (infClean_isIdempotentElem a.1) (finClean_isIdempotentElem a.2)
  · exact Prod.isUnit_iff.mpr ⟨infClean_isUnit a.1, finClean_isUnit a.2⟩

end R_151

/-- `RING_000151` (`𝔸_ℚ`) is **clean** (`PROP_000052`, `has_on_left = true`). -/
@[dart_ring_property]
theorem P_52_R_151 : P_52 R_151 := P_52.well_defined R_151.equiv.symm R_151.P_52_AB

end DartLean
