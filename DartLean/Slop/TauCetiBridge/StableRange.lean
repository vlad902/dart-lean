module

public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Regular.IdempotentCancellation
public import DartLean.Slop.Regular.StableRange
public import TauCeti.RingTheory.StableRange

@[expose] public section

/-! # Bridges between TauCeti and DART stable range one

* `P_27_iff_hasStableRangeLE_one`: `P_27` is TauCeti's `HasStableRangeLE · 1`.
* `isStableRange1_iff_tc`: the same for the standalone `IsStableRange1` predicate.
* `MP_6_P_27`, `MP_5_P_27`: stable range 1 passes to arbitrary/finite products, one-liners from
  `TauCeti.hasStableRangeLE_pi_iff`.
-/

universe u

namespace DartLean

/-- **`P_27` is TauCeti's stable range at most one.** -/
theorem P_27_iff_hasStableRangeLE_one (R : Type u) [Ring R] :
    P_27 R ↔ TauCeti.HasStableRangeLE R 1 :=
  isStableRange1_iff_hasStableRangeLE_one

/-- **`IsStableRange1` is TauCeti's stable range at most one.** -/
theorem isStableRange1_iff_tc (R : Type u) [Ring R] :
    IsStableRange1 R ↔ TauCeti.HasStableRangeLE R 1 :=
  isStableRange1_iff_hasStableRangeLE_one

/-- **`IsStableRange1'` (the right-handed form) is TauCeti's stable range at most one.** -/
theorem isStableRange1'_iff_tc (R : Type u) [Ring R] :
    IsStableRange1' R ↔ TauCeti.HasStableRangeLE R 1 := by
  constructor
  · intro h
    refine TauCeti.hasStableRangeLE_one_iff.mpr ?_
    intro a b x y hxy
    obtain ⟨c, hc⟩ := h a (b * y) x hxy
    exact ⟨y * c, by rwa [mul_assoc] at hc⟩
  · intro h a b x hx
    exact TauCeti.hasStableRangeLE_one_iff.mp h a b x 1 (by simpa using hx)

/-- **`MP_6` is TRUE for `P_27`**: an arbitrary nonempty product of stable-range-1 rings has
stable range 1, because unimodular rows shorten componentwise. -/
@[dart_metaproperty]
theorem MP_6_P_27 : MP_6.{u} P_27 := by
  intro ι _ R _ h
  refine (P_27_iff_hasStableRangeLE_one (∀ i, R i)).mpr ?_
  rw [TauCeti.hasStableRangeLE_pi_iff]
  exact fun i ↦ (P_27_iff_hasStableRangeLE_one (R i)).mp (h i)

/-- **`MP_5` is TRUE for `P_27`**, a free specialization of `MP_6_P_27`. -/
@[dart_metaproperty]
theorem MP_5_P_27 : MP_5.{u} P_27 := MP_5_of_MP_6 MP_6_P_27

end DartLean
